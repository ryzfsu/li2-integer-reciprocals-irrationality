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

def q11EdgeS005G005082P01U : Rat := ((162075715479662771863 : Rat) / 178187898934381622500)
def q11EdgeS005G005082P01LogArgument : Rat := ((67271053628423665302456588801296384490769 : Rat) / 31750927326649399359278026465732506250000)
def q11EdgeS005G005082P01AtanArgument : Rat := ((162075715479662771863 : Rat) / 202490780235000000000)
theorem q11EdgeS005G005082P01U_exact : q11EdgeS005G005082X - pinnedEdge 1 = q11EdgeS005G005082P01U := by
  have hBridge1 : q11EdgeS005G005082X = N3.frac (457792355160111760601) (356375797868763245000) := by simp only [q11EdgeS005G005082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (178187898934381622500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((457792355160111760601 : Int) * 32 - (12 : Int) * 356375797868763245000) * (178187898934381622500 : Int) = (162075715479662771863 : Int) * 356375797868763245000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G005082X - pinnedEdge 1) = N3.frac (162075715479662771863) (178187898934381622500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G005082P01U = N3.frac (162075715479662771863) (178187898934381622500) := by simp only [q11EdgeS005G005082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (178187898934381622500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (178187898934381622500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (162075715479662771863 : Int) * 178187898934381622500 = (162075715479662771863 : Int) * 178187898934381622500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G005082X - pinnedEdge 1) = q11EdgeS005G005082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G005082P01LogArgument_exact : q11EdgeS005G005082P01U ^ 2 + q11EdgeS005G005082Y ^ 2 = q11EdgeS005G005082P01LogArgument := by
  have hBridge1 : q11EdgeS005G005082P01U = N3.frac (162075715479662771863) (178187898934381622500) := by simp only [q11EdgeS005G005082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (178187898934381622500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (178187898934381622500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (31750927326649399359278026465732506250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (162075715479662771863 : Int) * (162075715479662771863 : Int) * (31750927326649399359278026465732506250000 : Int) = (26268537548244598647231588801296384490769 : Int) * 178187898934381622500 * 178187898934381622500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P01U * q11EdgeS005G005082P01U) = N3.frac (26268537548244598647231588801296384490769) (31750927326649399359278026465732506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P01U ^ 2) = (q11EdgeS005G005082P01U * q11EdgeS005G005082P01U) := pow_two q11EdgeS005G005082P01U
  have hBridge8 : (q11EdgeS005G005082P01U ^ 2) = N3.frac (26268537548244598647231588801296384490769) (31750927326649399359278026465732506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082Y = N3.frac (80996312094000000) (71275159573752649) := by simp only [q11EdgeS005G005082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5080148372263903897484484234517201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (80996312094000000 : Int) * (80996312094000000 : Int) * (5080148372263903897484484234517201 : Int) = (6560402572828650664836000000000000 : Int) * 71275159573752649 * 71275159573752649 := by decide +kernel
  have hBridge14 : (q11EdgeS005G005082Y * q11EdgeS005G005082Y) = N3.frac (6560402572828650664836000000000000) (5080148372263903897484484234517201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G005082Y ^ 2) = (q11EdgeS005G005082Y * q11EdgeS005G005082Y) := pow_two q11EdgeS005G005082Y
  have hBridge16 : (q11EdgeS005G005082Y ^ 2) = N3.frac (6560402572828650664836000000000000) (5080148372263903897484484234517201) := hBridge15.trans hBridge14
  have hInt17 : (31750927326649399359278026465732506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5080148372263903897484484234517201 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (31750927326649399359278026465732506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((26268537548244598647231588801296384490769 : Int) * 5080148372263903897484484234517201 + (6560402572828650664836000000000000 : Int) * 31750927326649399359278026465732506250000) * (31750927326649399359278026465732506250000 : Int) = (67271053628423665302456588801296384490769 : Int) * 31750927326649399359278026465732506250000 * 5080148372263903897484484234517201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G005082P01U ^ 2) + (q11EdgeS005G005082Y ^ 2)) = N3.frac (67271053628423665302456588801296384490769) (31750927326649399359278026465732506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G005082P01LogArgument = N3.frac (67271053628423665302456588801296384490769) (31750927326649399359278026465732506250000) := by simp only [q11EdgeS005G005082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (31750927326649399359278026465732506250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (31750927326649399359278026465732506250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (67271053628423665302456588801296384490769 : Int) * 31750927326649399359278026465732506250000 = (67271053628423665302456588801296384490769 : Int) * 31750927326649399359278026465732506250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G005082P01U ^ 2) + (q11EdgeS005G005082Y ^ 2)) = q11EdgeS005G005082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G005082P01AtanArgument_exact : q11EdgeS005G005082P01U / q11EdgeS005G005082Y = q11EdgeS005G005082P01AtanArgument := by
  have hBridge1 : q11EdgeS005G005082P01U = N3.frac (162075715479662771863) (178187898934381622500) := by simp only [q11EdgeS005G005082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082Y = N3.frac (80996312094000000) (71275159573752649) := by simp only [q11EdgeS005G005082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (178187898934381622500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (202490780235000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (80996312094000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (162075715479662771863 : Int) * 71275159573752649 * (202490780235000000000 : Int) = (162075715479662771863 : Int) * 178187898934381622500 * (80996312094000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P01U / q11EdgeS005G005082Y) = N3.frac (162075715479662771863) (202490780235000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G005082P01AtanArgument = N3.frac (162075715479662771863) (202490780235000000000) := by simp only [q11EdgeS005G005082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (202490780235000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (202490780235000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (162075715479662771863 : Int) * 202490780235000000000 = (162075715479662771863 : Int) * 202490780235000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G005082P01U / q11EdgeS005G005082Y) = q11EdgeS005G005082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G005082P01LogK : Int := 1
def q11EdgeS005G005082P01LogDown : Rat := ((582386971853 : Rat) / 549755813888)
def q11EdgeS005G005082P01LogUp : Rat := ((1164773943707 : Rat) / 1099511627776)
def q11EdgeS005G005082P01LogY : Rat := ((32631157965 : Rat) / 1132142785741)
theorem q11EdgeS005G005082P01LogK_exact : logRed q11EdgeS005G005082P01LogArgument = q11EdgeS005G005082P01LogK := by
  have hBridge1 : q11EdgeS005G005082P01LogArgument = N3.frac (67271053628423665302456588801296384490769) (31750927326649399359278026465732506250000) := by simp only [q11EdgeS005G005082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (31750927326649399359278026465732506250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (10305607184618712386911924300467529423329 : Int) * 67271053628423665302456588801296384490769 + (-21834608055937768972219447927687273334783 : Int) * 31750927326649399359278026465732506250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G005082P01LogArgument.num = (67271053628423665302456588801296384490769 : Int) ∧ q11EdgeS005G005082P01LogArgument.den = (31750927326649399359278026465732506250000 : Nat) := N3.canonical hInt2 (10305607184618712386911924300467529423329) (-21834608055937768972219447927687273334783) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 67271053628423665302456588801296384490769 := by decide +kernel
  have hInt6 : (67271053628423665302456588801296384490769 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 67271053628423665302456588801296384490769 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 31750927326649399359278026465732506250000 := by decide +kernel
  have hInt9 : (31750927326649399359278026465732506250000 : Nat) < 2 ^ (134 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 31750927326649399359278026465732506250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (31750927326649399359278026465732506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (63501854653298798718556052931465012500000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (67271053628423665302456588801296384490769 : Int) * 1 * (63501854653298798718556052931465012500000 : Int) = (67271053628423665302456588801296384490769 : Int) * 31750927326649399359278026465732506250000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082P01LogArgument / pow2z (1 : Int)) = N3.frac (67271053628423665302456588801296384490769) (63501854653298798718556052931465012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (63501854653298798718556052931465012500000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (67271053628423665302456588801296384490769 : Int) * 3 ≤ (4 : Int) * 63501854653298798718556052931465012500000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G005082P01LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (63501854653298798718556052931465012500000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 63501854653298798718556052931465012500000 ≤ (67271053628423665302456588801296384490769 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G005082P01LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G005082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G005082P01LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 67271053628423665302456588801296384490769 : Int) - (Nat.log2 31750927326649399359278026465732506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G005082P01LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G005082P01LogDown_exact : rdn (q11EdgeS005G005082P01LogArgument / pow2z q11EdgeS005G005082P01LogK) = q11EdgeS005G005082P01LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G005082P01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G005082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G005082P01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P01LogArgument = N3.frac (67271053628423665302456588801296384490769) (31750927326649399359278026465732506250000) := by simp only [q11EdgeS005G005082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (31750927326649399359278026465732506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (63501854653298798718556052931465012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (67271053628423665302456588801296384490769 : Int) * 1 * (63501854653298798718556052931465012500000 : Int) = (67271053628423665302456588801296384490769 : Int) * 31750927326649399359278026465732506250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P01LogArgument / pow2z q11EdgeS005G005082P01LogK) = N3.frac (67271053628423665302456588801296384490769) (63501854653298798718556052931465012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (63501854653298798718556052931465012500000 : Nat) := by decide +kernel
  have hInt17 : (1164773943706 : Int) * 63501854653298798718556052931465012500000 ≤ (67271053628423665302456588801296384490769 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (67271053628423665302456588801296384490769 : Int) * 1099511627776 < ((1164773943706 : Int)+1) * 63501854653298798718556052931465012500000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G005082P01LogArgument / pow2z q11EdgeS005G005082P01LogK)) = N3.frac (1164773943706) 1099511627776 := root129_rdn_cert (1164773943706 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G005082P01LogDown = N3.frac (582386971853) (549755813888) := by simp only [q11EdgeS005G005082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1164773943706 : Int) * 549755813888 = (582386971853 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G005082P01LogArgument / pow2z q11EdgeS005G005082P01LogK)) = q11EdgeS005G005082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G005082P01LogUp_exact : rup (q11EdgeS005G005082P01LogArgument / pow2z q11EdgeS005G005082P01LogK) = q11EdgeS005G005082P01LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G005082P01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G005082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G005082P01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P01LogArgument = N3.frac (67271053628423665302456588801296384490769) (31750927326649399359278026465732506250000) := by simp only [q11EdgeS005G005082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (31750927326649399359278026465732506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (63501854653298798718556052931465012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (67271053628423665302456588801296384490769 : Int) * 1 * (63501854653298798718556052931465012500000 : Int) = (67271053628423665302456588801296384490769 : Int) * 31750927326649399359278026465732506250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P01LogArgument / pow2z q11EdgeS005G005082P01LogK) = N3.frac (67271053628423665302456588801296384490769) (63501854653298798718556052931465012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (63501854653298798718556052931465012500000 : Nat) := by decide +kernel
  have hInt17 : ((1164773943707 : Int)-1) * 63501854653298798718556052931465012500000 < (67271053628423665302456588801296384490769 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (67271053628423665302456588801296384490769 : Int) * 1099511627776 ≤ (1164773943707 : Int) * 63501854653298798718556052931465012500000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G005082P01LogArgument / pow2z q11EdgeS005G005082P01LogK)) = N3.frac (1164773943707) 1099511627776 := root129_rup_cert (1164773943707 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G005082P01LogUp = N3.frac (1164773943707) (1099511627776) := by simp only [q11EdgeS005G005082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1164773943707 : Int) * 1099511627776 = (1164773943707 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G005082P01LogArgument / pow2z q11EdgeS005G005082P01LogK)) = q11EdgeS005G005082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G005082P01LogY_exact : logCoordinate q11EdgeS005G005082P01LogDown = q11EdgeS005G005082P01LogY := by
  have hBridge1 : q11EdgeS005G005082P01LogDown = N3.frac (582386971853) (549755813888) := by simp only [q11EdgeS005G005082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((582386971853 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (32631157965 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G005082P01LogDown - (1 : Rat)) = N3.frac (32631157965) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((582386971853 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1132142785741 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G005082P01LogDown + (1 : Rat)) = N3.frac (1132142785741) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1132142785741 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1132142785741 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (32631157965 : Int) * 549755813888 * (1132142785741 : Int) = (32631157965 : Int) * 549755813888 * (1132142785741 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G005082P01LogDown - (1 : Rat)) / (q11EdgeS005G005082P01LogDown + (1 : Rat))) = N3.frac (32631157965) (1132142785741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G005082P01LogDown = ((q11EdgeS005G005082P01LogDown - (1 : Rat)) / (q11EdgeS005G005082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G005082P01LogDown = N3.frac (32631157965) (1132142785741) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G005082P01LogY = N3.frac (32631157965) (1132142785741) := by simp only [q11EdgeS005G005082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1132142785741 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1132142785741 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (32631157965 : Int) * 1132142785741 = (32631157965 : Int) * 1132142785741 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G005082P01LogDown = q11EdgeS005G005082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G005082P01LogH0 : Rat := ((38064929042297628302615181607864967702807854788371183221921253076223694300303115298761651612539978555632705028072026947236 : Rat) / 38054386081920236449724336972532017669389054500926177977758776801167912046451242340430615182876164954781448390606937573411)
def q11EdgeS005G005082P01LogH1 : Rat := ((29704268220559938312100780183124692396008278306256549439395164971073345405824827783859354114361291 : Rat) / 89068382961640669048187283419228937674504785253131841897344527738958006076220559908045628607369793)
def q11EdgeS005G005082P01LogH2 : Rat := ((23177025510707937410091673756185626001840152740398564240370628367095554976 : Rat) / 115816359750717702405163310098211185017985474514716486916936114746751464255)
def q11EdgeS005G005082P01LogH3 : Rat := ((18083321708390941900842730758040800683944898578471 : Rat) / 126501460355634262030843703005873081186387029111197)
def q11EdgeS005G005082P01LogH4 : Rat := ((14108803292590541208580916 : Rat) / 126892981443233791458989019)
def q11EdgeS005G005082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G005082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G005082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G005082P01LogP1 : Rat := ((1064792470136782941225 : Rat) / 1281747287305391832919081)
def q11EdgeS005G005082P01LogP2 : Rat := ((1133783004459991791700374724510161804500625 : Rat) / 1642876108514730675725242896180169885537493884561)
def q11EdgeS005G005082P01LogP3 : Rat := ((1207243605918057850125322472944879526667026639313998929850765625 : Rat) / 2105751995467594589184787456331112454872463172994845216671565722668208441)
def q11EdgeS005G005082P01LogP4 : Rat := ((1285463901202325767030378694593328287753205271791753751043949451176333922505625390625 : Rat) / 2699041907928505122672341921794816293166811674337328542343773567847212305340016966910473594162721)
def q11EdgeS005G005082P01LogP5 : Rat := ((1368752282632889956465938427476425004809657640229039366202703618441910823061676938611369256287727041015625 : Rat) / 3459489643810930586338576088412001606308095863720561634341706981924355640586476576402783198443287723161949853691539779401)
def q11EdgeS005G005082P01LogP6 : Rat := ((1457437124030034963010518224227711712281014005099849935782032193724215437285010663993574971728688760788394781883833398681640625 : Rat) / 4434191466415756503272787919475321015259223950710914601514264663135186398214343689845571926452460071711497857287170069502209564699821324623650481)
theorem q11EdgeS005G005082P01LogH6_exact : hsum (q11EdgeS005G005082P01LogY ^ 2) 6 0 = q11EdgeS005G005082P01LogH6 := by
  have hBridge1 : q11EdgeS005G005082P01LogY = N3.frac (32631157965) (1132142785741) := by simp only [q11EdgeS005G005082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1132142785741 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1132142785741 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1281747287305391832919081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32631157965 : Int) * (32631157965 : Int) * (1281747287305391832919081 : Int) = (1064792470136782941225 : Int) * 1132142785741 * 1132142785741 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogY) = N3.frac (1064792470136782941225) (1281747287305391832919081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P01LogY ^ 2) = (q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogY) := pow_two q11EdgeS005G005082P01LogY
  have hBridge8 : (q11EdgeS005G005082P01LogY ^ 2) = N3.frac (1064792470136782941225) (1281747287305391832919081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G005082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G005082P01LogH5_exact : hsum (q11EdgeS005G005082P01LogY ^ 2) 5 1 = q11EdgeS005G005082P01LogH5 := by
  have hBridge1 : q11EdgeS005G005082P01LogY = N3.frac (32631157965) (1132142785741) := by simp only [q11EdgeS005G005082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1132142785741 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1132142785741 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1281747287305391832919081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32631157965 : Int) * (32631157965 : Int) * (1281747287305391832919081 : Int) = (1064792470136782941225 : Int) * 1132142785741 * 1132142785741 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogY) = N3.frac (1064792470136782941225) (1281747287305391832919081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P01LogY ^ 2) = (q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogY) := pow_two q11EdgeS005G005082P01LogY
  have hBridge8 : (q11EdgeS005G005082P01LogY ^ 2) = N3.frac (1064792470136782941225) (1281747287305391832919081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1281747287305391832919081 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1064792470136782941225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1281747287305391832919081 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P01LogY ^ 2) * q11EdgeS005G005082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G005082P01LogY ^ 2) * q11EdgeS005G005082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G005082P01LogY ^ 2) * q11EdgeS005G005082P01LogH6)) = q11EdgeS005G005082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P01LogY ^ 2) 5 0 q11EdgeS005G005082P01LogH6 q11EdgeS005G005082P01LogH5 q11EdgeS005G005082P01LogH6_exact hBridge32
theorem q11EdgeS005G005082P01LogH4_exact : hsum (q11EdgeS005G005082P01LogY ^ 2) 4 2 = q11EdgeS005G005082P01LogH4 := by
  have hBridge1 : q11EdgeS005G005082P01LogY = N3.frac (32631157965) (1132142785741) := by simp only [q11EdgeS005G005082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1132142785741 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1132142785741 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1281747287305391832919081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32631157965 : Int) * (32631157965 : Int) * (1281747287305391832919081 : Int) = (1064792470136782941225 : Int) * 1132142785741 * 1132142785741 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogY) = N3.frac (1064792470136782941225) (1281747287305391832919081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P01LogY ^ 2) = (q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogY) := pow_two q11EdgeS005G005082P01LogY
  have hBridge8 : (q11EdgeS005G005082P01LogY ^ 2) = N3.frac (1064792470136782941225) (1281747287305391832919081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P01LogH4 = N3.frac (14108803292590541208580916) (126892981443233791458989019) := by simp only [q11EdgeS005G005082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1281747287305391832919081 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14099220160359310162109891 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1064792470136782941225 : Int) * (1 : Int) * (14099220160359310162109891 : Int) = (1064792470136782941225 : Int) * 1281747287305391832919081 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P01LogY ^ 2) * q11EdgeS005G005082P01LogH5) = N3.frac (1064792470136782941225) (14099220160359310162109891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14099220160359310162109891 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (126892981443233791458989019 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14099220160359310162109891 + (1064792470136782941225 : Int) * 9) * (126892981443233791458989019 : Int) = (14108803292590541208580916 : Int) * 9 * 14099220160359310162109891 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G005082P01LogY ^ 2) * q11EdgeS005G005082P01LogH5)) = N3.frac (14108803292590541208580916) (126892981443233791458989019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (126892981443233791458989019 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (126892981443233791458989019 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (14108803292590541208580916 : Int) * 126892981443233791458989019 = (14108803292590541208580916 : Int) * 126892981443233791458989019 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G005082P01LogY ^ 2) * q11EdgeS005G005082P01LogH5)) = q11EdgeS005G005082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P01LogY ^ 2) 4 1 q11EdgeS005G005082P01LogH5 q11EdgeS005G005082P01LogH4 q11EdgeS005G005082P01LogH5_exact hBridge32
theorem q11EdgeS005G005082P01LogH3_exact : hsum (q11EdgeS005G005082P01LogY ^ 2) 3 3 = q11EdgeS005G005082P01LogH3 := by
  have hBridge1 : q11EdgeS005G005082P01LogY = N3.frac (32631157965) (1132142785741) := by simp only [q11EdgeS005G005082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1132142785741 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1132142785741 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1281747287305391832919081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32631157965 : Int) * (32631157965 : Int) * (1281747287305391832919081 : Int) = (1064792470136782941225 : Int) * 1132142785741 * 1132142785741 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogY) = N3.frac (1064792470136782941225) (1281747287305391832919081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P01LogY ^ 2) = (q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogY) := pow_two q11EdgeS005G005082P01LogY
  have hBridge8 : (q11EdgeS005G005082P01LogY ^ 2) = N3.frac (1064792470136782941225) (1281747287305391832919081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P01LogH3 = N3.frac (18083321708390941900842730758040800683944898578471) (126501460355634262030843703005873081186387029111197) := by simp only [q11EdgeS005G005082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P01LogH4 = N3.frac (14108803292590541208580916) (126892981443233791458989019) := by simp only [q11EdgeS005G005082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1281747287305391832919081 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (126892981443233791458989019 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (18071637193662037432977671857981868740912432730171 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1064792470136782941225 : Int) * (14108803292590541208580916 : Int) * (18071637193662037432977671857981868740912432730171 : Int) = (1669216389843495409294128579847420433209406900 : Int) * 1281747287305391832919081 * 126892981443233791458989019 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P01LogY ^ 2) * q11EdgeS005G005082P01LogH4) = N3.frac (1669216389843495409294128579847420433209406900) (18071637193662037432977671857981868740912432730171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (18071637193662037432977671857981868740912432730171 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (126501460355634262030843703005873081186387029111197 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 18071637193662037432977671857981868740912432730171 + (1669216389843495409294128579847420433209406900 : Int) * 7) * (126501460355634262030843703005873081186387029111197 : Int) = (18083321708390941900842730758040800683944898578471 : Int) * 7 * 18071637193662037432977671857981868740912432730171 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G005082P01LogY ^ 2) * q11EdgeS005G005082P01LogH4)) = N3.frac (18083321708390941900842730758040800683944898578471) (126501460355634262030843703005873081186387029111197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (126501460355634262030843703005873081186387029111197 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (126501460355634262030843703005873081186387029111197 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (18083321708390941900842730758040800683944898578471 : Int) * 126501460355634262030843703005873081186387029111197 = (18083321708390941900842730758040800683944898578471 : Int) * 126501460355634262030843703005873081186387029111197 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G005082P01LogY ^ 2) * q11EdgeS005G005082P01LogH4)) = q11EdgeS005G005082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P01LogY ^ 2) 3 2 q11EdgeS005G005082P01LogH4 q11EdgeS005G005082P01LogH3 q11EdgeS005G005082P01LogH4_exact hBridge32
theorem q11EdgeS005G005082P01LogH2_exact : hsum (q11EdgeS005G005082P01LogY ^ 2) 2 4 = q11EdgeS005G005082P01LogH2 := by
  have hBridge1 : q11EdgeS005G005082P01LogY = N3.frac (32631157965) (1132142785741) := by simp only [q11EdgeS005G005082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1132142785741 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1132142785741 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1281747287305391832919081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32631157965 : Int) * (32631157965 : Int) * (1281747287305391832919081 : Int) = (1064792470136782941225 : Int) * 1132142785741 * 1132142785741 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogY) = N3.frac (1064792470136782941225) (1281747287305391832919081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P01LogY ^ 2) = (q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogY) := pow_two q11EdgeS005G005082P01LogY
  have hBridge8 : (q11EdgeS005G005082P01LogY ^ 2) = N3.frac (1064792470136782941225) (1281747287305391832919081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P01LogH2 = N3.frac (23177025510707937410091673756185626001840152740398564240370628367095554976) (115816359750717702405163310098211185017985474514716486916936114746751464255) := by simp only [q11EdgeS005G005082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P01LogH3 = N3.frac (18083321708390941900842730758040800683944898578471) (126501460355634262030843703005873081186387029111197) := by simp only [q11EdgeS005G005082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1281747287305391832919081 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (126501460355634262030843703005873081186387029111197 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (23163271950143540481032662019642237003597094902943297383387222949350292851 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1064792470136782941225 : Int) * (18083321708390941900842730758040800683944898578471 : Int) * (23163271950143540481032662019642237003597094902943297383387222949350292851 : Int) = (2750712112879385811802347308677799648611567491053371396681083549052425 : Int) * 1281747287305391832919081 * 126501460355634262030843703005873081186387029111197 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P01LogY ^ 2) * q11EdgeS005G005082P01LogH3) = N3.frac (2750712112879385811802347308677799648611567491053371396681083549052425) (23163271950143540481032662019642237003597094902943297383387222949350292851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (23163271950143540481032662019642237003597094902943297383387222949350292851 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (115816359750717702405163310098211185017985474514716486916936114746751464255 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 23163271950143540481032662019642237003597094902943297383387222949350292851 + (2750712112879385811802347308677799648611567491053371396681083549052425 : Int) * 5) * (115816359750717702405163310098211185017985474514716486916936114746751464255 : Int) = (23177025510707937410091673756185626001840152740398564240370628367095554976 : Int) * 5 * 23163271950143540481032662019642237003597094902943297383387222949350292851 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G005082P01LogY ^ 2) * q11EdgeS005G005082P01LogH3)) = N3.frac (23177025510707937410091673756185626001840152740398564240370628367095554976) (115816359750717702405163310098211185017985474514716486916936114746751464255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (115816359750717702405163310098211185017985474514716486916936114746751464255 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (115816359750717702405163310098211185017985474514716486916936114746751464255 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (23177025510707937410091673756185626001840152740398564240370628367095554976 : Int) * 115816359750717702405163310098211185017985474514716486916936114746751464255 = (23177025510707937410091673756185626001840152740398564240370628367095554976 : Int) * 115816359750717702405163310098211185017985474514716486916936114746751464255 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G005082P01LogY ^ 2) * q11EdgeS005G005082P01LogH3)) = q11EdgeS005G005082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P01LogY ^ 2) 2 3 q11EdgeS005G005082P01LogH3 q11EdgeS005G005082P01LogH2 q11EdgeS005G005082P01LogH3_exact hBridge32
theorem q11EdgeS005G005082P01LogH1_exact : hsum (q11EdgeS005G005082P01LogY ^ 2) 1 5 = q11EdgeS005G005082P01LogH1 := by
  have hBridge1 : q11EdgeS005G005082P01LogY = N3.frac (32631157965) (1132142785741) := by simp only [q11EdgeS005G005082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1132142785741 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1132142785741 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1281747287305391832919081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32631157965 : Int) * (32631157965 : Int) * (1281747287305391832919081 : Int) = (1064792470136782941225 : Int) * 1132142785741 * 1132142785741 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogY) = N3.frac (1064792470136782941225) (1281747287305391832919081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P01LogY ^ 2) = (q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogY) := pow_two q11EdgeS005G005082P01LogY
  have hBridge8 : (q11EdgeS005G005082P01LogY ^ 2) = N3.frac (1064792470136782941225) (1281747287305391832919081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P01LogH1 = N3.frac (29704268220559938312100780183124692396008278306256549439395164971073345405824827783859354114361291) (89068382961640669048187283419228937674504785253131841897344527738958006076220559908045628607369793) := by simp only [q11EdgeS005G005082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P01LogH2 = N3.frac (23177025510707937410091673756185626001840152740398564240370628367095554976) (115816359750717702405163310098211185017985474514716486916936114746751464255) := by simp only [q11EdgeS005G005082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1281747287305391832919081 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (115816359750717702405163310098211185017985474514716486916936114746751464255 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (29689460987213556349395761139742979224834928417710613965781509246319335358740186636015209535789931 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1064792470136782941225 : Int) * (23177025510707937410091673756185626001840152740398564240370628367095554976 : Int) * (29689460987213556349395761139742979224834928417710613965781509246319335358740186636015209535789931 : Int) = (4935744448793987568339681127237723724449962848645157871218574918003349028213715948048192857120 : Int) * 1281747287305391832919081 * 115816359750717702405163310098211185017985474514716486916936114746751464255 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P01LogY ^ 2) * q11EdgeS005G005082P01LogH2) = N3.frac (4935744448793987568339681127237723724449962848645157871218574918003349028213715948048192857120) (29689460987213556349395761139742979224834928417710613965781509246319335358740186636015209535789931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (29689460987213556349395761139742979224834928417710613965781509246319335358740186636015209535789931 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (89068382961640669048187283419228937674504785253131841897344527738958006076220559908045628607369793 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 29689460987213556349395761139742979224834928417710613965781509246319335358740186636015209535789931 + (4935744448793987568339681127237723724449962848645157871218574918003349028213715948048192857120 : Int) * 3) * (89068382961640669048187283419228937674504785253131841897344527738958006076220559908045628607369793 : Int) = (29704268220559938312100780183124692396008278306256549439395164971073345405824827783859354114361291 : Int) * 3 * 29689460987213556349395761139742979224834928417710613965781509246319335358740186636015209535789931 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G005082P01LogY ^ 2) * q11EdgeS005G005082P01LogH2)) = N3.frac (29704268220559938312100780183124692396008278306256549439395164971073345405824827783859354114361291) (89068382961640669048187283419228937674504785253131841897344527738958006076220559908045628607369793) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (89068382961640669048187283419228937674504785253131841897344527738958006076220559908045628607369793 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (89068382961640669048187283419228937674504785253131841897344527738958006076220559908045628607369793 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (29704268220559938312100780183124692396008278306256549439395164971073345405824827783859354114361291 : Int) * 89068382961640669048187283419228937674504785253131841897344527738958006076220559908045628607369793 = (29704268220559938312100780183124692396008278306256549439395164971073345405824827783859354114361291 : Int) * 89068382961640669048187283419228937674504785253131841897344527738958006076220559908045628607369793 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G005082P01LogY ^ 2) * q11EdgeS005G005082P01LogH2)) = q11EdgeS005G005082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P01LogY ^ 2) 1 4 q11EdgeS005G005082P01LogH2 q11EdgeS005G005082P01LogH1 q11EdgeS005G005082P01LogH2_exact hBridge32
theorem q11EdgeS005G005082P01LogH0_exact : hsum (q11EdgeS005G005082P01LogY ^ 2) 0 6 = q11EdgeS005G005082P01LogH0 := by
  have hBridge1 : q11EdgeS005G005082P01LogY = N3.frac (32631157965) (1132142785741) := by simp only [q11EdgeS005G005082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1132142785741 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1132142785741 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1281747287305391832919081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32631157965 : Int) * (32631157965 : Int) * (1281747287305391832919081 : Int) = (1064792470136782941225 : Int) * 1132142785741 * 1132142785741 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogY) = N3.frac (1064792470136782941225) (1281747287305391832919081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P01LogY ^ 2) = (q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogY) := pow_two q11EdgeS005G005082P01LogY
  have hBridge8 : (q11EdgeS005G005082P01LogY ^ 2) = N3.frac (1064792470136782941225) (1281747287305391832919081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P01LogH0 = N3.frac (38064929042297628302615181607864967702807854788371183221921253076223694300303115298761651612539978555632705028072026947236) (38054386081920236449724336972532017669389054500926177977758776801167912046451242340430615182876164954781448390606937573411) := by simp only [q11EdgeS005G005082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P01LogH1 = N3.frac (29704268220559938312100780183124692396008278306256549439395164971073345405824827783859354114361291) (89068382961640669048187283419228937674504785253131841897344527738958006076220559908045628607369793) := by simp only [q11EdgeS005G005082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1281747287305391832919081 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (89068382961640669048187283419228937674504785253131841897344527738958006076220559908045628607369793 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (38054386081920236449724336972532017669389054500926177977758776801167912046451242340430615182876164954781448390606937573411 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1064792470136782941225 : Int) * (29704268220559938312100780183124692396008278306256549439395164971073345405824827783859354114361291 : Int) * (38054386081920236449724336972532017669389054500926177977758776801167912046451242340430615182876164954781448390606937573411 : Int) = (10542960377391852890844635332950033418800287445005244162476275055782253851872958331036429663813600851256637465089373825 : Int) * 1281747287305391832919081 * 89068382961640669048187283419228937674504785253131841897344527738958006076220559908045628607369793 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P01LogY ^ 2) * q11EdgeS005G005082P01LogH1) = N3.frac (10542960377391852890844635332950033418800287445005244162476275055782253851872958331036429663813600851256637465089373825) (38054386081920236449724336972532017669389054500926177977758776801167912046451242340430615182876164954781448390606937573411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (38054386081920236449724336972532017669389054500926177977758776801167912046451242340430615182876164954781448390606937573411 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (38054386081920236449724336972532017669389054500926177977758776801167912046451242340430615182876164954781448390606937573411 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 38054386081920236449724336972532017669389054500926177977758776801167912046451242340430615182876164954781448390606937573411 + (10542960377391852890844635332950033418800287445005244162476275055782253851872958331036429663813600851256637465089373825 : Int) * 1) * (38054386081920236449724336972532017669389054500926177977758776801167912046451242340430615182876164954781448390606937573411 : Int) = (38064929042297628302615181607864967702807854788371183221921253076223694300303115298761651612539978555632705028072026947236 : Int) * 1 * 38054386081920236449724336972532017669389054500926177977758776801167912046451242340430615182876164954781448390606937573411 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G005082P01LogY ^ 2) * q11EdgeS005G005082P01LogH1)) = N3.frac (38064929042297628302615181607864967702807854788371183221921253076223694300303115298761651612539978555632705028072026947236) (38054386081920236449724336972532017669389054500926177977758776801167912046451242340430615182876164954781448390606937573411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38054386081920236449724336972532017669389054500926177977758776801167912046451242340430615182876164954781448390606937573411 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (38054386081920236449724336972532017669389054500926177977758776801167912046451242340430615182876164954781448390606937573411 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (38064929042297628302615181607864967702807854788371183221921253076223694300303115298761651612539978555632705028072026947236 : Int) * 38054386081920236449724336972532017669389054500926177977758776801167912046451242340430615182876164954781448390606937573411 = (38064929042297628302615181607864967702807854788371183221921253076223694300303115298761651612539978555632705028072026947236 : Int) * 38054386081920236449724336972532017669389054500926177977758776801167912046451242340430615182876164954781448390606937573411 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G005082P01LogY ^ 2) * q11EdgeS005G005082P01LogH1)) = q11EdgeS005G005082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P01LogY ^ 2) 0 5 q11EdgeS005G005082P01LogH1 q11EdgeS005G005082P01LogH0 q11EdgeS005G005082P01LogH1_exact hBridge32
theorem q11EdgeS005G005082P01LogP0_exact : (q11EdgeS005G005082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G005082P01LogP0 := by
  have hBridge1 : q11EdgeS005G005082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G005082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G005082P01LogP1_exact : (q11EdgeS005G005082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G005082P01LogP1 := by
  have hBridge1 : q11EdgeS005G005082P01LogP1 = N3.frac (1064792470136782941225) (1281747287305391832919081) := by simp only [q11EdgeS005G005082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P01LogY = N3.frac (32631157965) (1132142785741) := by simp only [q11EdgeS005G005082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1132142785741 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1132142785741 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1281747287305391832919081 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (32631157965 : Int) * (32631157965 : Int) * (1281747287305391832919081 : Int) = (1064792470136782941225 : Int) * 1132142785741 * 1132142785741 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogY) = N3.frac (1064792470136782941225) (1281747287305391832919081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P01LogY ^ 2) = (q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogY) := pow_two q11EdgeS005G005082P01LogY
  have hBridge10 : (q11EdgeS005G005082P01LogY ^ 2) = N3.frac (1064792470136782941225) (1281747287305391832919081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1281747287305391832919081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1281747287305391832919081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1064792470136782941225 : Int) * (1281747287305391832919081 : Int) = (1064792470136782941225 : Int) * 1 * 1281747287305391832919081 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P01LogP0 * (q11EdgeS005G005082P01LogY ^ 2)) = N3.frac (1064792470136782941225) (1281747287305391832919081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1281747287305391832919081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1281747287305391832919081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1064792470136782941225 : Int) * 1281747287305391832919081 = (1064792470136782941225 : Int) * 1281747287305391832919081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P01LogP0 * (q11EdgeS005G005082P01LogY ^ 2)) = q11EdgeS005G005082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P01LogY ^ 2) 0 q11EdgeS005G005082P01LogP0 q11EdgeS005G005082P01LogP1 q11EdgeS005G005082P01LogP0_exact hBridge19
theorem q11EdgeS005G005082P01LogP2_exact : (q11EdgeS005G005082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G005082P01LogP2 := by
  have hBridge1 : q11EdgeS005G005082P01LogP2 = N3.frac (1133783004459991791700374724510161804500625) (1642876108514730675725242896180169885537493884561) := by simp only [q11EdgeS005G005082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P01LogP1 = N3.frac (1064792470136782941225) (1281747287305391832919081) := by simp only [q11EdgeS005G005082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P01LogY = N3.frac (32631157965) (1132142785741) := by simp only [q11EdgeS005G005082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1132142785741 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1132142785741 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1281747287305391832919081 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (32631157965 : Int) * (32631157965 : Int) * (1281747287305391832919081 : Int) = (1064792470136782941225 : Int) * 1132142785741 * 1132142785741 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogY) = N3.frac (1064792470136782941225) (1281747287305391832919081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P01LogY ^ 2) = (q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogY) := pow_two q11EdgeS005G005082P01LogY
  have hBridge10 : (q11EdgeS005G005082P01LogY ^ 2) = N3.frac (1064792470136782941225) (1281747287305391832919081) := hBridge9.trans hBridge8
  have hInt11 : (1281747287305391832919081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1281747287305391832919081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1642876108514730675725242896180169885537493884561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1064792470136782941225 : Int) * (1064792470136782941225 : Int) * (1642876108514730675725242896180169885537493884561 : Int) = (1133783004459991791700374724510161804500625 : Int) * 1281747287305391832919081 * 1281747287305391832919081 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P01LogP1 * (q11EdgeS005G005082P01LogY ^ 2)) = N3.frac (1133783004459991791700374724510161804500625) (1642876108514730675725242896180169885537493884561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1642876108514730675725242896180169885537493884561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1642876108514730675725242896180169885537493884561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1133783004459991791700374724510161804500625 : Int) * 1642876108514730675725242896180169885537493884561 = (1133783004459991791700374724510161804500625 : Int) * 1642876108514730675725242896180169885537493884561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P01LogP1 * (q11EdgeS005G005082P01LogY ^ 2)) = q11EdgeS005G005082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P01LogY ^ 2) 1 q11EdgeS005G005082P01LogP1 q11EdgeS005G005082P01LogP2 q11EdgeS005G005082P01LogP1_exact hBridge19
theorem q11EdgeS005G005082P01LogP3_exact : (q11EdgeS005G005082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G005082P01LogP3 := by
  have hBridge1 : q11EdgeS005G005082P01LogP3 = N3.frac (1207243605918057850125322472944879526667026639313998929850765625) (2105751995467594589184787456331112454872463172994845216671565722668208441) := by simp only [q11EdgeS005G005082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P01LogP2 = N3.frac (1133783004459991791700374724510161804500625) (1642876108514730675725242896180169885537493884561) := by simp only [q11EdgeS005G005082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P01LogY = N3.frac (32631157965) (1132142785741) := by simp only [q11EdgeS005G005082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1132142785741 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1132142785741 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1281747287305391832919081 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (32631157965 : Int) * (32631157965 : Int) * (1281747287305391832919081 : Int) = (1064792470136782941225 : Int) * 1132142785741 * 1132142785741 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogY) = N3.frac (1064792470136782941225) (1281747287305391832919081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P01LogY ^ 2) = (q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogY) := pow_two q11EdgeS005G005082P01LogY
  have hBridge10 : (q11EdgeS005G005082P01LogY ^ 2) = N3.frac (1064792470136782941225) (1281747287305391832919081) := hBridge9.trans hBridge8
  have hInt11 : (1642876108514730675725242896180169885537493884561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1281747287305391832919081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2105751995467594589184787456331112454872463172994845216671565722668208441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1133783004459991791700374724510161804500625 : Int) * (1064792470136782941225 : Int) * (2105751995467594589184787456331112454872463172994845216671565722668208441 : Int) = (1207243605918057850125322472944879526667026639313998929850765625 : Int) * 1642876108514730675725242896180169885537493884561 * 1281747287305391832919081 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P01LogP2 * (q11EdgeS005G005082P01LogY ^ 2)) = N3.frac (1207243605918057850125322472944879526667026639313998929850765625) (2105751995467594589184787456331112454872463172994845216671565722668208441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2105751995467594589184787456331112454872463172994845216671565722668208441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2105751995467594589184787456331112454872463172994845216671565722668208441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1207243605918057850125322472944879526667026639313998929850765625 : Int) * 2105751995467594589184787456331112454872463172994845216671565722668208441 = (1207243605918057850125322472944879526667026639313998929850765625 : Int) * 2105751995467594589184787456331112454872463172994845216671565722668208441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P01LogP2 * (q11EdgeS005G005082P01LogY ^ 2)) = q11EdgeS005G005082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P01LogY ^ 2) 2 q11EdgeS005G005082P01LogP2 q11EdgeS005G005082P01LogP3 q11EdgeS005G005082P01LogP2_exact hBridge19
theorem q11EdgeS005G005082P01LogP4_exact : (q11EdgeS005G005082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G005082P01LogP4 := by
  have hBridge1 : q11EdgeS005G005082P01LogP4 = N3.frac (1285463901202325767030378694593328287753205271791753751043949451176333922505625390625) (2699041907928505122672341921794816293166811674337328542343773567847212305340016966910473594162721) := by simp only [q11EdgeS005G005082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P01LogP3 = N3.frac (1207243605918057850125322472944879526667026639313998929850765625) (2105751995467594589184787456331112454872463172994845216671565722668208441) := by simp only [q11EdgeS005G005082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P01LogY = N3.frac (32631157965) (1132142785741) := by simp only [q11EdgeS005G005082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1132142785741 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1132142785741 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1281747287305391832919081 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (32631157965 : Int) * (32631157965 : Int) * (1281747287305391832919081 : Int) = (1064792470136782941225 : Int) * 1132142785741 * 1132142785741 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogY) = N3.frac (1064792470136782941225) (1281747287305391832919081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P01LogY ^ 2) = (q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogY) := pow_two q11EdgeS005G005082P01LogY
  have hBridge10 : (q11EdgeS005G005082P01LogY ^ 2) = N3.frac (1064792470136782941225) (1281747287305391832919081) := hBridge9.trans hBridge8
  have hInt11 : (2105751995467594589184787456331112454872463172994845216671565722668208441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1281747287305391832919081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2699041907928505122672341921794816293166811674337328542343773567847212305340016966910473594162721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1207243605918057850125322472944879526667026639313998929850765625 : Int) * (1064792470136782941225 : Int) * (2699041907928505122672341921794816293166811674337328542343773567847212305340016966910473594162721 : Int) = (1285463901202325767030378694593328287753205271791753751043949451176333922505625390625 : Int) * 2105751995467594589184787456331112454872463172994845216671565722668208441 * 1281747287305391832919081 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P01LogP3 * (q11EdgeS005G005082P01LogY ^ 2)) = N3.frac (1285463901202325767030378694593328287753205271791753751043949451176333922505625390625) (2699041907928505122672341921794816293166811674337328542343773567847212305340016966910473594162721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2699041907928505122672341921794816293166811674337328542343773567847212305340016966910473594162721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2699041907928505122672341921794816293166811674337328542343773567847212305340016966910473594162721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1285463901202325767030378694593328287753205271791753751043949451176333922505625390625 : Int) * 2699041907928505122672341921794816293166811674337328542343773567847212305340016966910473594162721 = (1285463901202325767030378694593328287753205271791753751043949451176333922505625390625 : Int) * 2699041907928505122672341921794816293166811674337328542343773567847212305340016966910473594162721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P01LogP3 * (q11EdgeS005G005082P01LogY ^ 2)) = q11EdgeS005G005082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P01LogY ^ 2) 3 q11EdgeS005G005082P01LogP3 q11EdgeS005G005082P01LogP4 q11EdgeS005G005082P01LogP3_exact hBridge19
theorem q11EdgeS005G005082P01LogP5_exact : (q11EdgeS005G005082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G005082P01LogP5 := by
  have hBridge1 : q11EdgeS005G005082P01LogP5 = N3.frac (1368752282632889956465938427476425004809657640229039366202703618441910823061676938611369256287727041015625) (3459489643810930586338576088412001606308095863720561634341706981924355640586476576402783198443287723161949853691539779401) := by simp only [q11EdgeS005G005082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P01LogP4 = N3.frac (1285463901202325767030378694593328287753205271791753751043949451176333922505625390625) (2699041907928505122672341921794816293166811674337328542343773567847212305340016966910473594162721) := by simp only [q11EdgeS005G005082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P01LogY = N3.frac (32631157965) (1132142785741) := by simp only [q11EdgeS005G005082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1132142785741 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1132142785741 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1281747287305391832919081 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (32631157965 : Int) * (32631157965 : Int) * (1281747287305391832919081 : Int) = (1064792470136782941225 : Int) * 1132142785741 * 1132142785741 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogY) = N3.frac (1064792470136782941225) (1281747287305391832919081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P01LogY ^ 2) = (q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogY) := pow_two q11EdgeS005G005082P01LogY
  have hBridge10 : (q11EdgeS005G005082P01LogY ^ 2) = N3.frac (1064792470136782941225) (1281747287305391832919081) := hBridge9.trans hBridge8
  have hInt11 : (2699041907928505122672341921794816293166811674337328542343773567847212305340016966910473594162721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1281747287305391832919081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3459489643810930586338576088412001606308095863720561634341706981924355640586476576402783198443287723161949853691539779401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1285463901202325767030378694593328287753205271791753751043949451176333922505625390625 : Int) * (1064792470136782941225 : Int) * (3459489643810930586338576088412001606308095863720561634341706981924355640586476576402783198443287723161949853691539779401 : Int) = (1368752282632889956465938427476425004809657640229039366202703618441910823061676938611369256287727041015625 : Int) * 2699041907928505122672341921794816293166811674337328542343773567847212305340016966910473594162721 * 1281747287305391832919081 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P01LogP4 * (q11EdgeS005G005082P01LogY ^ 2)) = N3.frac (1368752282632889956465938427476425004809657640229039366202703618441910823061676938611369256287727041015625) (3459489643810930586338576088412001606308095863720561634341706981924355640586476576402783198443287723161949853691539779401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3459489643810930586338576088412001606308095863720561634341706981924355640586476576402783198443287723161949853691539779401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3459489643810930586338576088412001606308095863720561634341706981924355640586476576402783198443287723161949853691539779401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1368752282632889956465938427476425004809657640229039366202703618441910823061676938611369256287727041015625 : Int) * 3459489643810930586338576088412001606308095863720561634341706981924355640586476576402783198443287723161949853691539779401 = (1368752282632889956465938427476425004809657640229039366202703618441910823061676938611369256287727041015625 : Int) * 3459489643810930586338576088412001606308095863720561634341706981924355640586476576402783198443287723161949853691539779401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P01LogP4 * (q11EdgeS005G005082P01LogY ^ 2)) = q11EdgeS005G005082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P01LogY ^ 2) 4 q11EdgeS005G005082P01LogP4 q11EdgeS005G005082P01LogP5 q11EdgeS005G005082P01LogP4_exact hBridge19
theorem q11EdgeS005G005082P01LogP6_exact : (q11EdgeS005G005082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G005082P01LogP6 := by
  have hBridge1 : q11EdgeS005G005082P01LogP6 = N3.frac (1457437124030034963010518224227711712281014005099849935782032193724215437285010663993574971728688760788394781883833398681640625) (4434191466415756503272787919475321015259223950710914601514264663135186398214343689845571926452460071711497857287170069502209564699821324623650481) := by simp only [q11EdgeS005G005082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P01LogP5 = N3.frac (1368752282632889956465938427476425004809657640229039366202703618441910823061676938611369256287727041015625) (3459489643810930586338576088412001606308095863720561634341706981924355640586476576402783198443287723161949853691539779401) := by simp only [q11EdgeS005G005082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P01LogY = N3.frac (32631157965) (1132142785741) := by simp only [q11EdgeS005G005082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1132142785741 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1132142785741 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1281747287305391832919081 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (32631157965 : Int) * (32631157965 : Int) * (1281747287305391832919081 : Int) = (1064792470136782941225 : Int) * 1132142785741 * 1132142785741 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogY) = N3.frac (1064792470136782941225) (1281747287305391832919081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P01LogY ^ 2) = (q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogY) := pow_two q11EdgeS005G005082P01LogY
  have hBridge10 : (q11EdgeS005G005082P01LogY ^ 2) = N3.frac (1064792470136782941225) (1281747287305391832919081) := hBridge9.trans hBridge8
  have hInt11 : (3459489643810930586338576088412001606308095863720561634341706981924355640586476576402783198443287723161949853691539779401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1281747287305391832919081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4434191466415756503272787919475321015259223950710914601514264663135186398214343689845571926452460071711497857287170069502209564699821324623650481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1368752282632889956465938427476425004809657640229039366202703618441910823061676938611369256287727041015625 : Int) * (1064792470136782941225 : Int) * (4434191466415756503272787919475321015259223950710914601514264663135186398214343689845571926452460071711497857287170069502209564699821324623650481 : Int) = (1457437124030034963010518224227711712281014005099849935782032193724215437285010663993574971728688760788394781883833398681640625 : Int) * 3459489643810930586338576088412001606308095863720561634341706981924355640586476576402783198443287723161949853691539779401 * 1281747287305391832919081 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P01LogP5 * (q11EdgeS005G005082P01LogY ^ 2)) = N3.frac (1457437124030034963010518224227711712281014005099849935782032193724215437285010663993574971728688760788394781883833398681640625) (4434191466415756503272787919475321015259223950710914601514264663135186398214343689845571926452460071711497857287170069502209564699821324623650481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4434191466415756503272787919475321015259223950710914601514264663135186398214343689845571926452460071711497857287170069502209564699821324623650481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4434191466415756503272787919475321015259223950710914601514264663135186398214343689845571926452460071711497857287170069502209564699821324623650481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1457437124030034963010518224227711712281014005099849935782032193724215437285010663993574971728688760788394781883833398681640625 : Int) * 4434191466415756503272787919475321015259223950710914601514264663135186398214343689845571926452460071711497857287170069502209564699821324623650481 = (1457437124030034963010518224227711712281014005099849935782032193724215437285010663993574971728688760788394781883833398681640625 : Int) * 4434191466415756503272787919475321015259223950710914601514264663135186398214343689845571926452460071711497857287170069502209564699821324623650481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P01LogP5 * (q11EdgeS005G005082P01LogY ^ 2)) = q11EdgeS005G005082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P01LogY ^ 2) 5 q11EdgeS005G005082P01LogP5 q11EdgeS005G005082P01LogP6 q11EdgeS005G005082P01LogP5_exact hBridge19
def q11EdgeS005G005082P01LogPositive : QI := ⟨((412761119487 : Rat) / 549755813888), ((1612348123 : Rat) / 2147483648)⟩
theorem q11EdgeS005G005082P01LogPositive_exact : logPos q11EdgeS005G005082P01LogArgument q11EdgeS005G005082P01LogK = q11EdgeS005G005082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G005082P01LogArgument q11EdgeS005G005082P01LogK q11EdgeS005G005082P01LogDown q11EdgeS005G005082P01LogUp q11EdgeS005G005082P01LogY q11EdgeS005G005082P01LogH0 q11EdgeS005G005082P01LogP6 q11EdgeS005G005082P01LogPositive
    q11EdgeS005G005082P01LogDown_exact q11EdgeS005G005082P01LogUp_exact q11EdgeS005G005082P01LogY_exact q11EdgeS005G005082P01LogH0_exact q11EdgeS005G005082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P01LogDown = N3.frac (582386971853) (549755813888) := by simp only [q11EdgeS005G005082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G005082P01LogUp = N3.frac (1164773943707) (1099511627776) := by simp only [q11EdgeS005G005082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G005082P01LogY = N3.frac (32631157965) (1132142785741) := by simp only [q11EdgeS005G005082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G005082P01LogH0 = N3.frac (38064929042297628302615181607864967702807854788371183221921253076223694300303115298761651612539978555632705028072026947236) (38054386081920236449724336972532017669389054500926177977758776801167912046451242340430615182876164954781448390606937573411) := by simp only [q11EdgeS005G005082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G005082P01LogP6 = N3.frac (1457437124030034963010518224227711712281014005099849935782032193724215437285010663993574971728688760788394781883833398681640625) (4434191466415756503272787919475321015259223950710914601514264663135186398214343689845571926452460071711497857287170069502209564699821324623650481) := by simp only [q11EdgeS005G005082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (582386971853 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G005082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1132142785741 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1132142785741 ≤ (32631157965 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G005082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1132142785741 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (38054386081920236449724336972532017669389054500926177977758776801167912046451242340430615182876164954781448390606937573411 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (43082998668448714728752318551606600682537558504212637600331787507386884806569781696425405346663791552536906278768559402122412231532551 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32631157965 : Int) * (38064929042297628302615181607864967702807854788371183221921253076223694300303115298761651612539978555632705028072026947236 : Int) * (43082998668448714728752318551606600682537558504212637600331787507386884806569781696425405346663791552536906278768559402122412231532551 : Int) = (1242102712505730075687490813653404447499946283642121724768470059920997554389061102695499622653089015126563338291268070712994636134740 : Int) * 1132142785741 * 38054386081920236449724336972532017669389054500926177977758776801167912046451242340430615182876164954781448390606937573411 := by decide +kernel
  have hBridge21 : (q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogH0) = N3.frac (1242102712505730075687490813653404447499946283642121724768470059920997554389061102695499622653089015126563338291268070712994636134740) (43082998668448714728752318551606600682537558504212637600331787507386884806569781696425405346663791552536906278768559402122412231532551) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (43082998668448714728752318551606600682537558504212637600331787507386884806569781696425405346663791552536906278768559402122412231532551 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (43082998668448714728752318551606600682537558504212637600331787507386884806569781696425405346663791552536906278768559402122412231532551 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (1242102712505730075687490813653404447499946283642121724768470059920997554389061102695499622653089015126563338291268070712994636134740 : Int) * (43082998668448714728752318551606600682537558504212637600331787507386884806569781696425405346663791552536906278768559402122412231532551 : Int) = (2484205425011460151374981627306808894999892567284243449536940119841995108778122205390999245306178030253126676582536141425989272269480 : Int) * 1 * 43082998668448714728752318551606600682537558504212637600331787507386884806569781696425405346663791552536906278768559402122412231532551 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogH0)) = N3.frac (2484205425011460151374981627306808894999892567284243449536940119841995108778122205390999245306178030253126676582536141425989272269480) (43082998668448714728752318551606600682537558504212637600331787507386884806569781696425405346663791552536906278768559402122412231532551) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1132142785741 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (4434191466415756503272787919475321015259223950710914601514264663135186398214343689845571926452460071711497857287170069502209564699821324623650481 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (5020137879296904412111191298794281521315818172803642534332312532671026875751679213045770694907272113190027813808849179504668121734030690904376333972054591421 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (32631157965 : Int) * (1457437124030034963010518224227711712281014005099849935782032193724215437285010663993574971728688760788394781883833398681640625 : Int) * (5020137879296904412111191298794281521315818172803642534332312532671026875751679213045770694907272113190027813808849179504668121734030690904376333972054591421 : Int) = (47557861018279368282469152131285751013922398470790518852298598322130355579738733703483882647549252075606208066433087912123437979736328125 : Int) * 1132142785741 * 4434191466415756503272787919475321015259223950710914601514264663135186398214343689845571926452460071711497857287170069502209564699821324623650481 := by decide +kernel
  have hBridge31 : (q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogP6) = N3.frac (47557861018279368282469152131285751013922398470790518852298598322130355579738733703483882647549252075606208066433087912123437979736328125) (5020137879296904412111191298794281521315818172803642534332312532671026875751679213045770694907272113190027813808849179504668121734030690904376333972054591421) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1132142785741 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1132142785741 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1281747287305391832919081 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (32631157965 : Int) * (32631157965 : Int) * (1281747287305391832919081 : Int) = (1064792470136782941225 : Int) * 1132142785741 * 1132142785741 := by decide +kernel
  have hBridge36 : (q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogY) = N3.frac (1064792470136782941225) (1281747287305391832919081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G005082P01LogY ^ 2) = (q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogY) := pow_two q11EdgeS005G005082P01LogY
  have hBridge38 : (q11EdgeS005G005082P01LogY ^ 2) = N3.frac (1064792470136782941225) (1281747287305391832919081) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1281747287305391832919081 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1281747287305391832919081 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1281747287305391832919081 - (1064792470136782941225 : Int) * 1) * (1281747287305391832919081 : Int) = (1280682494835255049977856 : Int) * 1 * 1281747287305391832919081 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G005082P01LogY ^ 2)) = N3.frac (1280682494835255049977856) (1281747287305391832919081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (5020137879296904412111191298794281521315818172803642534332312532671026875751679213045770694907272113190027813808849179504668121734030690904376333972054591421 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1281747287305391832919081 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (5015967474517533754174917050149057727223537287751101474373729907856181963728959667627795196955138605746489593685895107679640869016898855639175251425226653696 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1280682494835255049977856 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (47557861018279368282469152131285751013922398470790518852298598322130355579738733703483882647549252075606208066433087912123437979736328125 : Int) * 1281747287305391832919081 * (5015967474517533754174917050149057727223537287751101474373729907856181963728959667627795196955138605746489593685895107679640869016898855639175251425226653696 : Int) = (47557861018279368282469152131285751013922398470790518852298598322130355579738733703483882647549252075606208066433087912123437979736328125 : Int) * 5020137879296904412111191298794281521315818172803642534332312532671026875751679213045770694907272113190027813808849179504668121734030690904376333972054591421 * (1280682494835255049977856 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogP6) / ((1 : Rat) - (q11EdgeS005G005082P01LogY ^ 2))) = N3.frac (47557861018279368282469152131285751013922398470790518852298598322130355579738733703483882647549252075606208066433087912123437979736328125) (5015967474517533754174917050149057727223537287751101474373729907856181963728959667627795196955138605746489593685895107679640869016898855639175251425226653696) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (5015967474517533754174917050149057727223537287751101474373729907856181963728959667627795196955138605746489593685895107679640869016898855639175251425226653696 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2507983737258766877087458525074528863611768643875550737186864953928090981864479833813897598477569302873244796842947553839820434508449427819587625712613326848 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (47557861018279368282469152131285751013922398470790518852298598322130355579738733703483882647549252075606208066433087912123437979736328125 : Int) * (2507983737258766877087458525074528863611768643875550737186864953928090981864479833813897598477569302873244796842947553839820434508449427819587625712613326848 : Int) = (47557861018279368282469152131285751013922398470790518852298598322130355579738733703483882647549252075606208066433087912123437979736328125 : Int) * 1 * 5015967474517533754174917050149057727223537287751101474373729907856181963728959667627795196955138605746489593685895107679640869016898855639175251425226653696 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogP6) / ((1 : Rat) - (q11EdgeS005G005082P01LogY ^ 2)))) = N3.frac (47557861018279368282469152131285751013922398470790518852298598322130355579738733703483882647549252075606208066433087912123437979736328125) (2507983737258766877087458525074528863611768643875550737186864953928090981864479833813897598477569302873244796842947553839820434508449427819587625712613326848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS005G005082P01LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G005082P01LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS005G005082P01LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G005082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1164773943707 : Int) * 549755813888 - (582386971853 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G005082P01LogUp - q11EdgeS005G005082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1164773943706 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (582386971853 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1164773943706 : Int) = (1 : Int) * 1099511627776 * (582386971853 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G005082P01LogUp - q11EdgeS005G005082P01LogDown) / q11EdgeS005G005082P01LogDown) = N3.frac (1) (1164773943706) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (43082998668448714728752318551606600682537558504212637600331787507386884806569781696425405346663791552536906278768559402122412231532551 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (2507983737258766877087458525074528863611768643875550737186864953928090981864479833813897598477569302873244796842947553839820434508449427819587625712613326848 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (27587821109846435647962043775819817499729455082631058109055514493209000800509278171952873583253262331605692765272423092238024779592943706015463882838746595328 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((2484205425011460151374981627306808894999892567284243449536940119841995108778122205390999245306178030253126676582536141425989272269480 : Int) * 2507983737258766877087458525074528863611768643875550737186864953928090981864479833813897598477569302873244796842947553839820434508449427819587625712613326848 - (47557861018279368282469152131285751013922398470790518852298598322130355579738733703483882647549252075606208066433087912123437979736328125 : Int) * 43082998668448714728752318551606600682537558504212637600331787507386884806569781696425405346663791552536906278768559402122412231532551) * (27587821109846435647962043775819817499729455082631058109055514493209000800509278171952873583253262331605692765272423092238024779592943706015463882838746595328 : Int) = (1590739200693475945310732105819790245444353815845929612830295178547860438397141645109251048878884168993966006948743532693295448486561406504787694437332708065 : Int) * 43082998668448714728752318551606600682537558504212637600331787507386884806569781696425405346663791552536906278768559402122412231532551 * 2507983737258766877087458525074528863611768643875550737186864953928090981864479833813897598477569302873244796842947553839820434508449427819587625712613326848 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogP6) / ((1 : Rat) - (q11EdgeS005G005082P01LogY ^ 2))))) = N3.frac (1590739200693475945310732105819790245444353815845929612830295178547860438397141645109251048878884168993966006948743532693295448486561406504787694437332708065) (27587821109846435647962043775819817499729455082631058109055514493209000800509278171952873583253262331605692765272423092238024779592943706015463882838746595328) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G005082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (27587821109846435647962043775819817499729455082631058109055514493209000800509278171952873583253262331605692765272423092238024779592943706015463882838746595328 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (13154898219035356353741666686925801038613059560122994474914319273571491623167647443748890678049689451029631025921069666022312536045524456985217992228864000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((1590739200693475945310732105819790245444353815845929612830295178547860438397141645109251048878884168993966006948743532693295448486561406504787694437332708065 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 27587821109846435647962043775819817499729455082631058109055514493209000800509278171952873583253262331605692765272423092238024779592943706015463882838746595328) * (13154898219035356353741666686925801038613059560122994474914319273571491623167647443748890678049689451029631025921069666022312536045524456985217992228864000000000000000000000 : Int) = (9876804170978390729542208790931002817640115290658376484666303943774225943764654289400343381491114668685774948544190418593438870388073253846282773968482929904048239554115413 : Int) * 27587821109846435647962043775819817499729455082631058109055514493209000800509278171952873583253262331605692765272423092238024779592943706015463882838746595328 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogP6) / ((1 : Rat) - (q11EdgeS005G005082P01LogY ^ 2))))) + ((q11EdgeS005G005082P01LogK : Rat) * L2.lo)) = N3.frac (9876804170978390729542208790931002817640115290658376484666303943774225943764654289400343381491114668685774948544190418593438870388073253846282773968482929904048239554115413) (13154898219035356353741666686925801038613059560122994474914319273571491623167647443748890678049689451029631025921069666022312536045524456985217992228864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (43082998668448714728752318551606600682537558504212637600331787507386884806569781696425405346663791552536906278768559402122412231532551 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (2507983737258766877087458525074528863611768643875550737186864953928090981864479833813897598477569302873244796842947553839820434508449427819587625712613326848 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (27587821109846435647962043775819817499729455082631058109055514493209000800509278171952873583253262331605692765272423092238024779592943706015463882838746595328 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((2484205425011460151374981627306808894999892567284243449536940119841995108778122205390999245306178030253126676582536141425989272269480 : Int) * 2507983737258766877087458525074528863611768643875550737186864953928090981864479833813897598477569302873244796842947553839820434508449427819587625712613326848 + (47557861018279368282469152131285751013922398470790518852298598322130355579738733703483882647549252075606208066433087912123437979736328125 : Int) * 43082998668448714728752318551606600682537558504212637600331787507386884806569781696425405346663791552536906278768559402122412231532551) * (27587821109846435647962043775819817499729455082631058109055514493209000800509278171952873583253262331605692765272423092238024779592943706015463882838746595328 : Int) = (1590739200693475946357005048221936347658675162734216135136587944905251853147710808196118871633136310470611425194827078356632025948089340571503329991531926815 : Int) * 43082998668448714728752318551606600682537558504212637600331787507386884806569781696425405346663791552536906278768559402122412231532551 * 2507983737258766877087458525074528863611768643875550737186864953928090981864479833813897598477569302873244796842947553839820434508449427819587625712613326848 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogP6) / ((1 : Rat) - (q11EdgeS005G005082P01LogY ^ 2))))) = N3.frac (1590739200693475946357005048221936347658675162734216135136587944905251853147710808196118871633136310470611425194827078356632025948089340571503329991531926815) (27587821109846435647962043775819817499729455082631058109055514493209000800509278171952873583253262331605692765272423092238024779592943706015463882838746595328) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (27587821109846435647962043775819817499729455082631058109055514493209000800509278171952873583253262331605692765272423092238024779592943706015463882838746595328 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1164773943706 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (27587821109846435647962043775819817499729455082631058109055514493209000800509278171952873583253262331605692765272423092238024779592943706015463882838746595328 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((1590739200693475946357005048221936347658675162734216135136587944905251853147710808196118871633136310470611425194827078356632025948089340571503329991531926815 : Int) * 1164773943706 + (1 : Int) * 27587821109846435647962043775819817499729455082631058109055514493209000800509278171952873583253262331605692765272423092238024779592943706015463882838746595328) * (27587821109846435647962043775819817499729455082631058109055514493209000800509278171952873583253262331605692765272423092238024779592943706015463882838746595328 : Int) = (1590739200717161075354713691654029111698780690822437586921199779365837446247672155865051543419121144527246884705291984379074012736588421982455353864101795103 : Int) * 27587821109846435647962043775819817499729455082631058109055514493209000800509278171952873583253262331605692765272423092238024779592943706015463882838746595328 * 1164773943706 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogP6) / ((1 : Rat) - (q11EdgeS005G005082P01LogY ^ 2))))) + ((q11EdgeS005G005082P01LogUp - q11EdgeS005G005082P01LogDown) / q11EdgeS005G005082P01LogDown)) = N3.frac (1590739200717161075354713691654029111698780690822437586921199779365837446247672155865051543419121144527246884705291984379074012736588421982455353864101795103) (27587821109846435647962043775819817499729455082631058109055514493209000800509278171952873583253262331605692765272423092238024779592943706015463882838746595328) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G005082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (27587821109846435647962043775819817499729455082631058109055514493209000800509278171952873583253262331605692765272423092238024779592943706015463882838746595328 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (13154898219035356353741666686925801038613059560122994474914319273571491623167647443748890678049689451029631025921069666022312536045524456985217992228864000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((1590739200717161075354713691654029111698780690822437586921199779365837446247672155865051543419121144527246884705291984379074012736588421982455353864101795103 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 27587821109846435647962043775819817499729455082631058109055514493209000800509278171952873583253262331605692765272423092238024779592943706015463882838746595328) * (13154898219035356353741666686925801038613059560122994474914319273571491623167647443748890678049689451029631025921069666022312536045524456985217992228864000000000000000000000 : Int) = (9876804170989684679657207325583753453694339743035852123814364769074732567013510845934638222943115407642814663042615765929914365256971377859184883213002178267550486354938027 : Int) * 27587821109846435647962043775819817499729455082631058109055514493209000800509278171952873583253262331605692765272423092238024779592943706015463882838746595328 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogP6) / ((1 : Rat) - (q11EdgeS005G005082P01LogY ^ 2))))) + ((q11EdgeS005G005082P01LogUp - q11EdgeS005G005082P01LogDown) / q11EdgeS005G005082P01LogDown)) + ((q11EdgeS005G005082P01LogK : Rat) * L2.hi)) = N3.frac (9876804170989684679657207325583753453694339743035852123814364769074732567013510845934638222943115407642814663042615765929914365256971377859184883213002178267550486354938027) (13154898219035356353741666686925801038613059560122994474914319273571491623167647443748890678049689451029631025921069666022312536045524456985217992228864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (13154898219035356353741666686925801038613059560122994474914319273571491623167647443748890678049689451029631025921069666022312536045524456985217992228864000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (825522238974 : Int) * 13154898219035356353741666686925801038613059560122994474914319273571491623167647443748890678049689451029631025921069666022312536045524456985217992228864000000000000000000000 ≤ (9876804170978390729542208790931002817640115290658376484666303943774225943764654289400343381491114668685774948544190418593438870388073253846282773968482929904048239554115413 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (9876804170978390729542208790931002817640115290658376484666303943774225943764654289400343381491114668685774948544190418593438870388073253846282773968482929904048239554115413 : Int) * 1099511627776 < ((825522238974 : Int)+1) * 13154898219035356353741666686925801038613059560122994474914319273571491623167647443748890678049689451029631025921069666022312536045524456985217992228864000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogP6) / ((1 : Rat) - (q11EdgeS005G005082P01LogY ^ 2))))) + ((q11EdgeS005G005082P01LogK : Rat) * L2.lo))) = N3.frac (825522238974) 1099511627776 := root129_rdn_cert (825522238974 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (13154898219035356353741666686925801038613059560122994474914319273571491623167647443748890678049689451029631025921069666022312536045524456985217992228864000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((825522238976 : Int)-1) * 13154898219035356353741666686925801038613059560122994474914319273571491623167647443748890678049689451029631025921069666022312536045524456985217992228864000000000000000000000 < (9876804170989684679657207325583753453694339743035852123814364769074732567013510845934638222943115407642814663042615765929914365256971377859184883213002178267550486354938027 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (9876804170989684679657207325583753453694339743035852123814364769074732567013510845934638222943115407642814663042615765929914365256971377859184883213002178267550486354938027 : Int) * 1099511627776 ≤ (825522238976 : Int) * 13154898219035356353741666686925801038613059560122994474914319273571491623167647443748890678049689451029631025921069666022312536045524456985217992228864000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogP6) / ((1 : Rat) - (q11EdgeS005G005082P01LogY ^ 2))))) + ((q11EdgeS005G005082P01LogUp - q11EdgeS005G005082P01LogDown) / q11EdgeS005G005082P01LogDown)) + ((q11EdgeS005G005082P01LogK : Rat) * L2.hi))) = N3.frac (825522238976) 1099511627776 := root129_rup_cert (825522238976 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G005082P01LogPositive.lo = N3.frac (412761119487) (549755813888) := by simp only [q11EdgeS005G005082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G005082P01LogPositive.hi = N3.frac (1612348123) (2147483648) := by simp only [q11EdgeS005G005082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (825522238974 : Int) * 549755813888 = (412761119487 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogP6) / ((1 : Rat) - (q11EdgeS005G005082P01LogY ^ 2))))) + ((q11EdgeS005G005082P01LogK : Rat) * L2.lo))) = q11EdgeS005G005082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (825522238976 : Int) * 2147483648 = (1612348123 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G005082P01LogY * q11EdgeS005G005082P01LogP6) / ((1 : Rat) - (q11EdgeS005G005082P01LogY ^ 2))))) + ((q11EdgeS005G005082P01LogUp - q11EdgeS005G005082P01LogDown) / q11EdgeS005G005082P01LogDown)) + ((q11EdgeS005G005082P01LogK : Rat) * L2.hi))) = q11EdgeS005G005082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G005082P01LogValue : QI := ⟨((412761119487 : Rat) / 549755813888), ((1612348123 : Rat) / 2147483648)⟩
theorem q11EdgeS005G005082P01LogValue_exact : logI q11EdgeS005G005082P01LogArgument = q11EdgeS005G005082P01LogValue := by
  refine q11LogI082_exact q11EdgeS005G005082P01LogArgument q11EdgeS005G005082P01LogK q11EdgeS005G005082P01LogPositive q11EdgeS005G005082P01LogValue q11EdgeS005G005082P01LogK_exact q11EdgeS005G005082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P01LogArgument = N3.frac (67271053628423665302456588801296384490769) (31750927326649399359278026465732506250000) := by simp only [q11EdgeS005G005082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (31750927326649399359278026465732506250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 31750927326649399359278026465732506250000 < (67271053628423665302456588801296384490769 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G005082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082P01LogPositive.lo = N3.frac (412761119487) (549755813888) := by simp only [q11EdgeS005G005082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G005082P01LogPositive.hi = N3.frac (1612348123) (2147483648) := by simp only [q11EdgeS005G005082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G005082P01LogValue.lo = N3.frac (412761119487) (549755813888) := by simp only [q11EdgeS005G005082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G005082P01LogValue.hi = N3.frac (1612348123) (2147483648) := by simp only [q11EdgeS005G005082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (412761119487 : Int) * 549755813888 = (412761119487 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G005082P01LogPositive.lo = q11EdgeS005G005082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1612348123 : Int) * 2147483648 = (1612348123 : Int) * 2147483648 := by decide +kernel
  have hBridge20 : q11EdgeS005G005082P01LogPositive.hi = q11EdgeS005G005082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G005082P01AtanMagnitude : Rat := ((162075715479662771863 : Rat) / 202490780235000000000)
def q11EdgeS005G005082P01AtanReduced : Rat := ((162075715479662771863 : Rat) / 202490780235000000000)
def q11EdgeS005G005082P01AtanRatio : Rat := ((40830521213651087452 : Rat) / 1296190267378988315589)
def q11EdgeS005G005082P01AtanDown : Rat := ((34635063981 : Rat) / 1099511627776)
def q11EdgeS005G005082P01AtanUp : Rat := ((17317531991 : Rat) / 549755813888)
def q11EdgeS005G005082P01AtanIndex : Nat := 3
theorem q11EdgeS005G005082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G005082P01AtanArgument = q11EdgeS005G005082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G005082P01AtanArgument = N3.frac (162075715479662771863) (202490780235000000000) := by simp only [q11EdgeS005G005082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (202490780235000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 202490780235000000000 ≤ (162075715479662771863 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G005082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G005082P01AtanMagnitude = N3.frac (162075715479662771863) (202490780235000000000) := by simp only [q11EdgeS005G005082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (202490780235000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (202490780235000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (162075715479662771863 : Int) * 202490780235000000000 = (162075715479662771863 : Int) * 202490780235000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G005082P01AtanArgument = q11EdgeS005G005082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G005082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G005082P01AtanMagnitude = q11EdgeS005G005082P01AtanReduced := by
  have hBridge1 : q11EdgeS005G005082P01AtanMagnitude = N3.frac (162075715479662771863) (202490780235000000000) := by simp only [q11EdgeS005G005082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (202490780235000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (162075715479662771863 : Int) * 1 ≤ (1 : Int) * 202490780235000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G005082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G005082P01AtanReduced = N3.frac (162075715479662771863) (202490780235000000000) := by simp only [q11EdgeS005G005082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (202490780235000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (202490780235000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (162075715479662771863 : Int) * 202490780235000000000 = (162075715479662771863 : Int) * 202490780235000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G005082P01AtanMagnitude = q11EdgeS005G005082P01AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G005082P01AtanIndex_exact : atIdx q11EdgeS005G005082P01AtanReduced = q11EdgeS005G005082P01AtanIndex := by
  have hBridge1 : q11EdgeS005G005082P01AtanReduced = N3.frac (162075715479662771863) (202490780235000000000) := by simp only [q11EdgeS005G005082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (202490780235000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 202490780235000000000 ≤ (162075715479662771863 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G005082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (202490780235000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 202490780235000000000 ≤ (162075715479662771863 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G005082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (202490780235000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 202490780235000000000 ≤ (162075715479662771863 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G005082P01AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G005082P01AtanIndex]
theorem q11EdgeS005G005082P01AtanRatio_exact : (q11EdgeS005G005082P01AtanReduced - (q11EdgeS005G005082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G005082P01AtanReduced * ((q11EdgeS005G005082P01AtanIndex : Rat) / 4)) = q11EdgeS005G005082P01AtanRatio := by
  have hBridge1 : q11EdgeS005G005082P01AtanReduced = N3.frac (162075715479662771863) (202490780235000000000) := by simp only [q11EdgeS005G005082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G005082P01AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G005082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G005082P01AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G005082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (202490780235000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (202490780235000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((162075715479662771863 : Int) * 4 - (3 : Int) * 202490780235000000000) * (202490780235000000000 : Int) = (10207630303412771863 : Int) * 202490780235000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G005082P01AtanReduced - ((q11EdgeS005G005082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (10207630303412771863) (202490780235000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (202490780235000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (269987706980000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (162075715479662771863 : Int) * (3 : Int) * (269987706980000000000 : Int) = (162075715479662771863 : Int) * 202490780235000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082P01AtanReduced * ((q11EdgeS005G005082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (162075715479662771863) (269987706980000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (269987706980000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (269987706980000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 269987706980000000000 + (162075715479662771863 : Int) * 1) * (269987706980000000000 : Int) = (432063422459662771863 : Int) * 1 * 269987706980000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G005082P01AtanReduced * ((q11EdgeS005G005082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (432063422459662771863) (269987706980000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (202490780235000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (269987706980000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1296190267378988315589 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (432063422459662771863 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (10207630303412771863 : Int) * 269987706980000000000 * (1296190267378988315589 : Int) = (40830521213651087452 : Int) * 202490780235000000000 * (432063422459662771863 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G005082P01AtanReduced - ((q11EdgeS005G005082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G005082P01AtanReduced * ((q11EdgeS005G005082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (40830521213651087452) (1296190267378988315589) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G005082P01AtanRatio = N3.frac (40830521213651087452) (1296190267378988315589) := by simp only [q11EdgeS005G005082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1296190267378988315589 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1296190267378988315589 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (40830521213651087452 : Int) * 1296190267378988315589 = (40830521213651087452 : Int) * 1296190267378988315589 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G005082P01AtanReduced - ((q11EdgeS005G005082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G005082P01AtanReduced * ((q11EdgeS005G005082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G005082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G005082P01AtanDown_exact : rdn q11EdgeS005G005082P01AtanRatio = q11EdgeS005G005082P01AtanDown := by
  have hBridge1 : q11EdgeS005G005082P01AtanRatio = N3.frac (40830521213651087452) (1296190267378988315589) := by simp only [q11EdgeS005G005082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1296190267378988315589 : Nat) := by decide +kernel
  have hInt3 : (34635063981 : Int) * 1296190267378988315589 ≤ (40830521213651087452 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (40830521213651087452 : Int) * 1099511627776 < ((34635063981 : Int)+1) * 1296190267378988315589 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G005082P01AtanRatio) = N3.frac (34635063981) 1099511627776 := root129_rdn_cert (34635063981 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G005082P01AtanDown = N3.frac (34635063981) (1099511627776) := by simp only [q11EdgeS005G005082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (34635063981 : Int) * 1099511627776 = (34635063981 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G005082P01AtanRatio) = q11EdgeS005G005082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G005082P01AtanUp_exact : rup q11EdgeS005G005082P01AtanRatio = q11EdgeS005G005082P01AtanUp := by
  have hBridge1 : q11EdgeS005G005082P01AtanRatio = N3.frac (40830521213651087452) (1296190267378988315589) := by simp only [q11EdgeS005G005082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1296190267378988315589 : Nat) := by decide +kernel
  have hInt3 : ((34635063982 : Int)-1) * 1296190267378988315589 < (40830521213651087452 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (40830521213651087452 : Int) * 1099511627776 ≤ (34635063982 : Int) * 1296190267378988315589 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G005082P01AtanRatio) = N3.frac (34635063982) 1099511627776 := root129_rup_cert (34635063982 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G005082P01AtanUp = N3.frac (17317531991) (549755813888) := by simp only [q11EdgeS005G005082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (34635063982 : Int) * 549755813888 = (17317531991 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G005082P01AtanRatio) = q11EdgeS005G005082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G005082P01AtanH0 : Rat := ((141976795675064729049351783116212525308779241020357822870636278670442629881291865614229766958616134284588103955219274378451 : Rat) / (55 * 2 ^ 400))
def q11EdgeS005G005082P01AtanH1 : Rat := ((117409393409165032094893591061816533474688680083870539680179351170131364239455124129615422247651567 : Rat) / (165 * 2 ^ 320))
def q11EdgeS005G005082P01AtanH2 : Rat := ((19421553197616534166739571404948583589436134942042341817465203718402037411 : Rat) / (55 * 2 ^ 240))
def q11EdgeS005G005082P01AtanH3 : Rat := ((16064120710176229541142860744077924543719810989175 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G005082P01AtanH4 : Rat := ((13287387726848209249652687 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G005082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G005082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G005082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G005082P01AtanP1 : Rat := ((1199587656967963568361 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G005082P01AtanP2 : Rat := ((1439010546749888633064088973306160320226321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G005082P01AtanP3 : Rat := ((1726219290127887107339530401503851560707525617203392118275029881 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G005082P01AtanP4 : Rat := ((2070751353657413419171829614938482249314793554088685940705432222597749419616661195041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G005082P01AtanP5 : Rat := ((2484047764497135460001881530558406549138090675217361199532710330995586692915859810845252116976644957697801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G005082P01AtanP6 : Rat := ((2979833037609626483279951029458459717468906481629309950782569137283889605031985592734022148169252058272326898095397351442874161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G005082P01AtanH6_exact : hsum (-q11EdgeS005G005082P01AtanDown ^ 2) 6 0 = q11EdgeS005G005082P01AtanH6 := by
  have hBridge1 : q11EdgeS005G005082P01AtanDown = N3.frac (34635063981) (1099511627776) := by simp only [q11EdgeS005G005082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34635063981 : Int) * (34635063981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1199587656967963568361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082P01AtanDown * q11EdgeS005G005082P01AtanDown) = N3.frac (1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P01AtanDown ^ 2) = (q11EdgeS005G005082P01AtanDown * q11EdgeS005G005082P01AtanDown) := pow_two q11EdgeS005G005082P01AtanDown
  have hBridge8 : (q11EdgeS005G005082P01AtanDown ^ 2) = N3.frac (1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P01AtanDown ^ 2)) = N3.frac (-1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G005082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G005082P01AtanH5_exact : hsum (-q11EdgeS005G005082P01AtanDown ^ 2) 5 1 = q11EdgeS005G005082P01AtanH5 := by
  have hBridge1 : q11EdgeS005G005082P01AtanDown = N3.frac (34635063981) (1099511627776) := by simp only [q11EdgeS005G005082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34635063981 : Int) * (34635063981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1199587656967963568361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082P01AtanDown * q11EdgeS005G005082P01AtanDown) = N3.frac (1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P01AtanDown ^ 2) = (q11EdgeS005G005082P01AtanDown * q11EdgeS005G005082P01AtanDown) := pow_two q11EdgeS005G005082P01AtanDown
  have hBridge8 : (q11EdgeS005G005082P01AtanDown ^ 2) = N3.frac (1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P01AtanDown ^ 2)) = N3.frac (-1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1199587656967963568361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P01AtanDown ^ 2)) * q11EdgeS005G005082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G005082P01AtanDown ^ 2)) * q11EdgeS005G005082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G005082P01AtanDown ^ 2)) * q11EdgeS005G005082P01AtanH6)) = q11EdgeS005G005082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P01AtanDown ^ 2) 5 0 q11EdgeS005G005082P01AtanH6 q11EdgeS005G005082P01AtanH5 q11EdgeS005G005082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d87f0e5be0864068 : q11EdgeS005G005082P01AtanH4 = N3.frac (13287387726848209249652687) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G005082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P01AtanH4_exact : hsum (-q11EdgeS005G005082P01AtanDown ^ 2) 4 2 = q11EdgeS005G005082P01AtanH4 := by
  have hBridge1 : q11EdgeS005G005082P01AtanDown = N3.frac (34635063981) (1099511627776) := by simp only [q11EdgeS005G005082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34635063981 : Int) * (34635063981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1199587656967963568361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082P01AtanDown * q11EdgeS005G005082P01AtanDown) = N3.frac (1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P01AtanDown ^ 2) = (q11EdgeS005G005082P01AtanDown * q11EdgeS005G005082P01AtanDown) := pow_two q11EdgeS005G005082P01AtanDown
  have hBridge8 : (q11EdgeS005G005082P01AtanDown ^ 2) = N3.frac (1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P01AtanDown ^ 2)) = N3.frac (-1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P01AtanH4 = N3.frac (13287387726848209249652687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d87f0e5be0864068
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1199587656967963568361 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1199587656967963568361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P01AtanDown ^ 2)) * q11EdgeS005G005082P01AtanH5) = N3.frac (-1199587656967963568361) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1199587656967963568361 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13287387726848209249652687 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G005082P01AtanDown ^ 2)) * q11EdgeS005G005082P01AtanH5)) = N3.frac (13287387726848209249652687) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13287387726848209249652687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13287387726848209249652687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G005082P01AtanDown ^ 2)) * q11EdgeS005G005082P01AtanH5)) = q11EdgeS005G005082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P01AtanDown ^ 2) 4 1 q11EdgeS005G005082P01AtanH5 q11EdgeS005G005082P01AtanH4 q11EdgeS005G005082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e320409632fb4b6f : q11EdgeS005G005082P01AtanH3 = N3.frac (16064120710176229541142860744077924543719810989175) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G005082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P01AtanH3_exact : hsum (-q11EdgeS005G005082P01AtanDown ^ 2) 3 3 = q11EdgeS005G005082P01AtanH3 := by
  have hBridge1 : q11EdgeS005G005082P01AtanDown = N3.frac (34635063981) (1099511627776) := by simp only [q11EdgeS005G005082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34635063981 : Int) * (34635063981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1199587656967963568361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082P01AtanDown * q11EdgeS005G005082P01AtanDown) = N3.frac (1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P01AtanDown ^ 2) = (q11EdgeS005G005082P01AtanDown * q11EdgeS005G005082P01AtanDown) := pow_two q11EdgeS005G005082P01AtanDown
  have hBridge8 : (q11EdgeS005G005082P01AtanDown ^ 2) = N3.frac (1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P01AtanDown ^ 2)) = N3.frac (-1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P01AtanH3 = N3.frac (16064120710176229541142860744077924543719810989175) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e320409632fb4b6f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P01AtanH4 = N3.frac (13287387726848209249652687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d87f0e5be0864068
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1199587656967963568361 : Int) * (13287387726848209249652687 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1771042923386079871096059400169810356492426223 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P01AtanDown ^ 2)) * q11EdgeS005G005082P01AtanH4) = N3.frac (-1771042923386079871096059400169810356492426223) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1771042923386079871096059400169810356492426223 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16064120710176229541142860744077924543719810989175 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G005082P01AtanDown ^ 2)) * q11EdgeS005G005082P01AtanH4)) = N3.frac (16064120710176229541142860744077924543719810989175) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16064120710176229541142860744077924543719810989175 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16064120710176229541142860744077924543719810989175 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G005082P01AtanDown ^ 2)) * q11EdgeS005G005082P01AtanH4)) = q11EdgeS005G005082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P01AtanDown ^ 2) 3 2 q11EdgeS005G005082P01AtanH4 q11EdgeS005G005082P01AtanH3 q11EdgeS005G005082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c0276fc5abe956a2 : q11EdgeS005G005082P01AtanH2 = N3.frac (19421553197616534166739571404948583589436134942042341817465203718402037411) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G005082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P01AtanH2_exact : hsum (-q11EdgeS005G005082P01AtanDown ^ 2) 2 4 = q11EdgeS005G005082P01AtanH2 := by
  have hBridge1 : q11EdgeS005G005082P01AtanDown = N3.frac (34635063981) (1099511627776) := by simp only [q11EdgeS005G005082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34635063981 : Int) * (34635063981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1199587656967963568361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082P01AtanDown * q11EdgeS005G005082P01AtanDown) = N3.frac (1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P01AtanDown ^ 2) = (q11EdgeS005G005082P01AtanDown * q11EdgeS005G005082P01AtanDown) := pow_two q11EdgeS005G005082P01AtanDown
  have hBridge8 : (q11EdgeS005G005082P01AtanDown ^ 2) = N3.frac (1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P01AtanDown ^ 2)) = N3.frac (-1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P01AtanH2 = N3.frac (19421553197616534166739571404948583589436134942042341817465203718402037411) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c0276fc5abe956a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P01AtanH3 = N3.frac (16064120710176229541142860744077924543719810989175) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e320409632fb4b6f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1199587656967963568361 : Int) * (16064120710176229541142860744077924543719810989175 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-2752902989138691735340220644704016933237584717893344374492899163356025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P01AtanDown ^ 2)) * q11EdgeS005G005082P01AtanH3) = N3.frac (-2752902989138691735340220644704016933237584717893344374492899163356025) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-2752902989138691735340220644704016933237584717893344374492899163356025 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19421553197616534166739571404948583589436134942042341817465203718402037411 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G005082P01AtanDown ^ 2)) * q11EdgeS005G005082P01AtanH3)) = N3.frac (19421553197616534166739571404948583589436134942042341817465203718402037411) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19421553197616534166739571404948583589436134942042341817465203718402037411 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19421553197616534166739571404948583589436134942042341817465203718402037411 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G005082P01AtanDown ^ 2)) * q11EdgeS005G005082P01AtanH3)) = q11EdgeS005G005082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P01AtanDown ^ 2) 2 3 q11EdgeS005G005082P01AtanH3 q11EdgeS005G005082P01AtanH2 q11EdgeS005G005082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dc3a83b554e7635f : q11EdgeS005G005082P01AtanH1 = N3.frac (117409393409165032094893591061816533474688680083870539680179351170131364239455124129615422247651567) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G005082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P01AtanH1_exact : hsum (-q11EdgeS005G005082P01AtanDown ^ 2) 1 5 = q11EdgeS005G005082P01AtanH1 := by
  have hBridge1 : q11EdgeS005G005082P01AtanDown = N3.frac (34635063981) (1099511627776) := by simp only [q11EdgeS005G005082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34635063981 : Int) * (34635063981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1199587656967963568361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082P01AtanDown * q11EdgeS005G005082P01AtanDown) = N3.frac (1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P01AtanDown ^ 2) = (q11EdgeS005G005082P01AtanDown * q11EdgeS005G005082P01AtanDown) := pow_two q11EdgeS005G005082P01AtanDown
  have hBridge8 : (q11EdgeS005G005082P01AtanDown ^ 2) = N3.frac (1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P01AtanDown ^ 2)) = N3.frac (-1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P01AtanH1 = N3.frac (117409393409165032094893591061816533474688680083870539680179351170131364239455124129615422247651567) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dc3a83b554e7635f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P01AtanH2 = N3.frac (19421553197616534166739571404948583589436134942042341817465203718402037411) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c0276fc5abe956a2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-1199587656967963568361 : Int) * (19421553197616534166739571404948583589436134942042341817465203718402037411 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-23297855495007478944200925836277609486689548581787555635979086696906892826702040549164177953371 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P01AtanDown ^ 2)) * q11EdgeS005G005082P01AtanH2) = N3.frac (-23297855495007478944200925836277609486689548581787555635979086696906892826702040549164177953371) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-23297855495007478944200925836277609486689548581787555635979086696906892826702040549164177953371 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117409393409165032094893591061816533474688680083870539680179351170131364239455124129615422247651567 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G005082P01AtanDown ^ 2)) * q11EdgeS005G005082P01AtanH2)) = N3.frac (117409393409165032094893591061816533474688680083870539680179351170131364239455124129615422247651567) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117409393409165032094893591061816533474688680083870539680179351170131364239455124129615422247651567 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117409393409165032094893591061816533474688680083870539680179351170131364239455124129615422247651567 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G005082P01AtanDown ^ 2)) * q11EdgeS005G005082P01AtanH2)) = q11EdgeS005G005082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P01AtanDown ^ 2) 1 4 q11EdgeS005G005082P01AtanH2 q11EdgeS005G005082P01AtanH1 q11EdgeS005G005082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9afb8d08ad178142 : q11EdgeS005G005082P01AtanH0 = N3.frac (141976795675064729049351783116212525308779241020357822870636278670442629881291865614229766958616134284588103955219274378451) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G005082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P01AtanH0_exact : hsum (-q11EdgeS005G005082P01AtanDown ^ 2) 0 6 = q11EdgeS005G005082P01AtanH0 := by
  have hBridge1 : q11EdgeS005G005082P01AtanDown = N3.frac (34635063981) (1099511627776) := by simp only [q11EdgeS005G005082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34635063981 : Int) * (34635063981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1199587656967963568361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082P01AtanDown * q11EdgeS005G005082P01AtanDown) = N3.frac (1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P01AtanDown ^ 2) = (q11EdgeS005G005082P01AtanDown * q11EdgeS005G005082P01AtanDown) := pow_two q11EdgeS005G005082P01AtanDown
  have hBridge8 : (q11EdgeS005G005082P01AtanDown ^ 2) = N3.frac (1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P01AtanDown ^ 2)) = N3.frac (-1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P01AtanH0 = N3.frac (141976795675064729049351783116212525308779241020357822870636278670442629881291865614229766958616134284588103955219274378451) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9afb8d08ad178142
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P01AtanH1 = N3.frac (117409393409165032094893591061816533474688680083870539680179351170131364239455124129615422247651567) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dc3a83b554e7635f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-1199587656967963568361 : Int) * (117409393409165032094893591061816533474688680083870539680179351170131364239455124129615422247651567 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-46947619715243381723771343953127779354577585249470335049985939292989329634400090400727471791446444386570503281837757229 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P01AtanDown ^ 2)) * q11EdgeS005G005082P01AtanH1) = N3.frac (-46947619715243381723771343953127779354577585249470335049985939292989329634400090400727471791446444386570503281837757229) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-46947619715243381723771343953127779354577585249470335049985939292989329634400090400727471791446444386570503281837757229 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141976795675064729049351783116212525308779241020357822870636278670442629881291865614229766958616134284588103955219274378451 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G005082P01AtanDown ^ 2)) * q11EdgeS005G005082P01AtanH1)) = N3.frac (141976795675064729049351783116212525308779241020357822870636278670442629881291865614229766958616134284588103955219274378451) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141976795675064729049351783116212525308779241020357822870636278670442629881291865614229766958616134284588103955219274378451 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141976795675064729049351783116212525308779241020357822870636278670442629881291865614229766958616134284588103955219274378451 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G005082P01AtanDown ^ 2)) * q11EdgeS005G005082P01AtanH1)) = q11EdgeS005G005082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P01AtanDown ^ 2) 0 5 q11EdgeS005G005082P01AtanH1 q11EdgeS005G005082P01AtanH0 q11EdgeS005G005082P01AtanH1_exact hBridge33
theorem q11EdgeS005G005082P01AtanP0_exact : (q11EdgeS005G005082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G005082P01AtanP0 := by
  have hBridge1 : q11EdgeS005G005082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G005082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_95fb22e35665b700 : q11EdgeS005G005082P01AtanP1 = N3.frac (1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G005082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P01AtanP1_exact : (q11EdgeS005G005082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G005082P01AtanP1 := by
  have hBridge1 : q11EdgeS005G005082P01AtanP1 = N3.frac (1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_95fb22e35665b700
  have hBridge2 : q11EdgeS005G005082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P01AtanDown = N3.frac (34635063981) (1099511627776) := by simp only [q11EdgeS005G005082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34635063981 : Int) * (34635063981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1199587656967963568361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082P01AtanDown * q11EdgeS005G005082P01AtanDown) = N3.frac (1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P01AtanDown ^ 2) = (q11EdgeS005G005082P01AtanDown * q11EdgeS005G005082P01AtanDown) := pow_two q11EdgeS005G005082P01AtanDown
  have hBridge10 : (q11EdgeS005G005082P01AtanDown ^ 2) = N3.frac (1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1199587656967963568361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1199587656967963568361 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P01AtanP0 * (q11EdgeS005G005082P01AtanDown ^ 2)) = N3.frac (1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1199587656967963568361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1199587656967963568361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P01AtanP0 * (q11EdgeS005G005082P01AtanDown ^ 2)) = q11EdgeS005G005082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P01AtanDown ^ 2) 0 q11EdgeS005G005082P01AtanP0 q11EdgeS005G005082P01AtanP1 q11EdgeS005G005082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_aded7f24b9d70fa3 : q11EdgeS005G005082P01AtanP2 = N3.frac (1439010546749888633064088973306160320226321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G005082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P01AtanP2_exact : (q11EdgeS005G005082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G005082P01AtanP2 := by
  have hBridge1 : q11EdgeS005G005082P01AtanP2 = N3.frac (1439010546749888633064088973306160320226321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aded7f24b9d70fa3
  have hBridge2 : q11EdgeS005G005082P01AtanP1 = N3.frac (1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_95fb22e35665b700
  have hBridge3 : q11EdgeS005G005082P01AtanDown = N3.frac (34635063981) (1099511627776) := by simp only [q11EdgeS005G005082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34635063981 : Int) * (34635063981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1199587656967963568361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082P01AtanDown * q11EdgeS005G005082P01AtanDown) = N3.frac (1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P01AtanDown ^ 2) = (q11EdgeS005G005082P01AtanDown * q11EdgeS005G005082P01AtanDown) := pow_two q11EdgeS005G005082P01AtanDown
  have hBridge10 : (q11EdgeS005G005082P01AtanDown ^ 2) = N3.frac (1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1199587656967963568361 : Int) * (1199587656967963568361 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1439010546749888633064088973306160320226321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P01AtanP1 * (q11EdgeS005G005082P01AtanDown ^ 2)) = N3.frac (1439010546749888633064088973306160320226321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1439010546749888633064088973306160320226321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1439010546749888633064088973306160320226321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P01AtanP1 * (q11EdgeS005G005082P01AtanDown ^ 2)) = q11EdgeS005G005082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P01AtanDown ^ 2) 1 q11EdgeS005G005082P01AtanP1 q11EdgeS005G005082P01AtanP2 q11EdgeS005G005082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_54be04532b26ab51 : q11EdgeS005G005082P01AtanP3 = N3.frac (1726219290127887107339530401503851560707525617203392118275029881) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G005082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P01AtanP3_exact : (q11EdgeS005G005082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G005082P01AtanP3 := by
  have hBridge1 : q11EdgeS005G005082P01AtanP3 = N3.frac (1726219290127887107339530401503851560707525617203392118275029881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_54be04532b26ab51
  have hBridge2 : q11EdgeS005G005082P01AtanP2 = N3.frac (1439010546749888633064088973306160320226321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aded7f24b9d70fa3
  have hBridge3 : q11EdgeS005G005082P01AtanDown = N3.frac (34635063981) (1099511627776) := by simp only [q11EdgeS005G005082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34635063981 : Int) * (34635063981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1199587656967963568361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082P01AtanDown * q11EdgeS005G005082P01AtanDown) = N3.frac (1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P01AtanDown ^ 2) = (q11EdgeS005G005082P01AtanDown * q11EdgeS005G005082P01AtanDown) := pow_two q11EdgeS005G005082P01AtanDown
  have hBridge10 : (q11EdgeS005G005082P01AtanDown ^ 2) = N3.frac (1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1439010546749888633064088973306160320226321 : Int) * (1199587656967963568361 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1726219290127887107339530401503851560707525617203392118275029881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P01AtanP2 * (q11EdgeS005G005082P01AtanDown ^ 2)) = N3.frac (1726219290127887107339530401503851560707525617203392118275029881) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1726219290127887107339530401503851560707525617203392118275029881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1726219290127887107339530401503851560707525617203392118275029881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P01AtanP2 * (q11EdgeS005G005082P01AtanDown ^ 2)) = q11EdgeS005G005082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P01AtanDown ^ 2) 2 q11EdgeS005G005082P01AtanP2 q11EdgeS005G005082P01AtanP3 q11EdgeS005G005082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_92394ae3764d4c95 : q11EdgeS005G005082P01AtanP4 = N3.frac (2070751353657413419171829614938482249314793554088685940705432222597749419616661195041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G005082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P01AtanP4_exact : (q11EdgeS005G005082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G005082P01AtanP4 := by
  have hBridge1 : q11EdgeS005G005082P01AtanP4 = N3.frac (2070751353657413419171829614938482249314793554088685940705432222597749419616661195041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_92394ae3764d4c95
  have hBridge2 : q11EdgeS005G005082P01AtanP3 = N3.frac (1726219290127887107339530401503851560707525617203392118275029881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_54be04532b26ab51
  have hBridge3 : q11EdgeS005G005082P01AtanDown = N3.frac (34635063981) (1099511627776) := by simp only [q11EdgeS005G005082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34635063981 : Int) * (34635063981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1199587656967963568361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082P01AtanDown * q11EdgeS005G005082P01AtanDown) = N3.frac (1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P01AtanDown ^ 2) = (q11EdgeS005G005082P01AtanDown * q11EdgeS005G005082P01AtanDown) := pow_two q11EdgeS005G005082P01AtanDown
  have hBridge10 : (q11EdgeS005G005082P01AtanDown ^ 2) = N3.frac (1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1726219290127887107339530401503851560707525617203392118275029881 : Int) * (1199587656967963568361 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2070751353657413419171829614938482249314793554088685940705432222597749419616661195041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P01AtanP3 * (q11EdgeS005G005082P01AtanDown ^ 2)) = N3.frac (2070751353657413419171829614938482249314793554088685940705432222597749419616661195041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2070751353657413419171829614938482249314793554088685940705432222597749419616661195041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2070751353657413419171829614938482249314793554088685940705432222597749419616661195041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P01AtanP3 * (q11EdgeS005G005082P01AtanDown ^ 2)) = q11EdgeS005G005082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P01AtanDown ^ 2) 3 q11EdgeS005G005082P01AtanP3 q11EdgeS005G005082P01AtanP4 q11EdgeS005G005082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0d6c06968aaa21f2 : q11EdgeS005G005082P01AtanP5 = N3.frac (2484047764497135460001881530558406549138090675217361199532710330995586692915859810845252116976644957697801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G005082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P01AtanP5_exact : (q11EdgeS005G005082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G005082P01AtanP5 := by
  have hBridge1 : q11EdgeS005G005082P01AtanP5 = N3.frac (2484047764497135460001881530558406549138090675217361199532710330995586692915859810845252116976644957697801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0d6c06968aaa21f2
  have hBridge2 : q11EdgeS005G005082P01AtanP4 = N3.frac (2070751353657413419171829614938482249314793554088685940705432222597749419616661195041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_92394ae3764d4c95
  have hBridge3 : q11EdgeS005G005082P01AtanDown = N3.frac (34635063981) (1099511627776) := by simp only [q11EdgeS005G005082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34635063981 : Int) * (34635063981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1199587656967963568361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082P01AtanDown * q11EdgeS005G005082P01AtanDown) = N3.frac (1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P01AtanDown ^ 2) = (q11EdgeS005G005082P01AtanDown * q11EdgeS005G005082P01AtanDown) := pow_two q11EdgeS005G005082P01AtanDown
  have hBridge10 : (q11EdgeS005G005082P01AtanDown ^ 2) = N3.frac (1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2070751353657413419171829614938482249314793554088685940705432222597749419616661195041 : Int) * (1199587656967963568361 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2484047764497135460001881530558406549138090675217361199532710330995586692915859810845252116976644957697801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P01AtanP4 * (q11EdgeS005G005082P01AtanDown ^ 2)) = N3.frac (2484047764497135460001881530558406549138090675217361199532710330995586692915859810845252116976644957697801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2484047764497135460001881530558406549138090675217361199532710330995586692915859810845252116976644957697801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2484047764497135460001881530558406549138090675217361199532710330995586692915859810845252116976644957697801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P01AtanP4 * (q11EdgeS005G005082P01AtanDown ^ 2)) = q11EdgeS005G005082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P01AtanDown ^ 2) 4 q11EdgeS005G005082P01AtanP4 q11EdgeS005G005082P01AtanP5 q11EdgeS005G005082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_55aec7e2c246cf7d : q11EdgeS005G005082P01AtanP6 = N3.frac (2979833037609626483279951029458459717468906481629309950782569137283889605031985592734022148169252058272326898095397351442874161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G005082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P01AtanP6_exact : (q11EdgeS005G005082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G005082P01AtanP6 := by
  have hBridge1 : q11EdgeS005G005082P01AtanP6 = N3.frac (2979833037609626483279951029458459717468906481629309950782569137283889605031985592734022148169252058272326898095397351442874161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_55aec7e2c246cf7d
  have hBridge2 : q11EdgeS005G005082P01AtanP5 = N3.frac (2484047764497135460001881530558406549138090675217361199532710330995586692915859810845252116976644957697801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0d6c06968aaa21f2
  have hBridge3 : q11EdgeS005G005082P01AtanDown = N3.frac (34635063981) (1099511627776) := by simp only [q11EdgeS005G005082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34635063981 : Int) * (34635063981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1199587656967963568361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082P01AtanDown * q11EdgeS005G005082P01AtanDown) = N3.frac (1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P01AtanDown ^ 2) = (q11EdgeS005G005082P01AtanDown * q11EdgeS005G005082P01AtanDown) := pow_two q11EdgeS005G005082P01AtanDown
  have hBridge10 : (q11EdgeS005G005082P01AtanDown ^ 2) = N3.frac (1199587656967963568361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2484047764497135460001881530558406549138090675217361199532710330995586692915859810845252116976644957697801 : Int) * (1199587656967963568361 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2979833037609626483279951029458459717468906481629309950782569137283889605031985592734022148169252058272326898095397351442874161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P01AtanP5 * (q11EdgeS005G005082P01AtanDown ^ 2)) = N3.frac (2979833037609626483279951029458459717468906481629309950782569137283889605031985592734022148169252058272326898095397351442874161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2979833037609626483279951029458459717468906481629309950782569137283889605031985592734022148169252058272326898095397351442874161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2979833037609626483279951029458459717468906481629309950782569137283889605031985592734022148169252058272326898095397351442874161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P01AtanP5 * (q11EdgeS005G005082P01AtanDown ^ 2)) = q11EdgeS005G005082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P01AtanDown ^ 2) 5 q11EdgeS005G005082P01AtanP5 q11EdgeS005G005082P01AtanP6 q11EdgeS005G005082P01AtanP5_exact hBridge19
def q11EdgeS005G005082P01AtanSeries : QI := ⟨((77281647147168764955896607655450472308115964993877770691813026523770406566039005459159847300230312529373010374205028201277438432778245508839724560312940306373 : Rat) / (715 * 2 ^ 520)), ((77281647149400815180725279971022083507908523272870480854405624427261746431896912992248163512006931854202844373488746233098822236249439785423023499911274225723 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS005G005082P01AtanShifted : QI := ⟨((157979931928552890235971925226795985731819429349294364182759043129319183355345028000799238161472439286664189445243788431052637028684011885131871352697008720877200399335015093 : Rat) / (68187713623046875 * 2 ^ 520)), ((157979931928765755133440762724418313934343479853469961205556286345194100533471976187649513954532864221381715792482347012903238914936763109967416897350732687429266745991249227 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS005G005082P01AtanPositive : QI := ⟨((157979931928552890235971925226795985731819429349294364182759043129319183355345028000799238161472439286664189445243788431052637028684011885131871352697008720877200399335015093 : Rat) / (68187713623046875 * 2 ^ 520)), ((157979931928765755133440762724418313934343479853469961205556286345194100533471976187649513954532864221381715792482347012903238914936763109967416897350732687429266745991249227 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS005G005082P01AtanValue : QI := ⟨((742160566557 : Rat) / 1099511627776), ((742160566559 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_314d98223439162e : q11EdgeS005G005082P01AtanSeries.lo = N3.frac (77281647147168764955896607655450472308115964993877770691813026523770406566039005459159847300230312529373010374205028201277438432778245508839724560312940306373) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1125b1e739deb07d : q11EdgeS005G005082P01AtanSeries.hi = N3.frac (77281647149400815180725279971022083507908523272870480854405624427261746431896912992248163512006931854202844373488746233098822236249439785423023499911274225723) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P01AtanSeries_exact : atser q11EdgeS005G005082P01AtanRatio = q11EdgeS005G005082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G005082P01AtanRatio q11EdgeS005G005082P01AtanDown q11EdgeS005G005082P01AtanUp q11EdgeS005G005082P01AtanH0 q11EdgeS005G005082P01AtanP6 q11EdgeS005G005082P01AtanSeries
    q11EdgeS005G005082P01AtanDown_exact q11EdgeS005G005082P01AtanUp_exact q11EdgeS005G005082P01AtanH0_exact q11EdgeS005G005082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P01AtanDown = N3.frac (34635063981) (1099511627776) := by simp only [q11EdgeS005G005082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G005082P01AtanUp = N3.frac (17317531991) (549755813888) := by simp only [q11EdgeS005G005082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G005082P01AtanH0 = N3.frac (141976795675064729049351783116212525308779241020357822870636278670442629881291865614229766958616134284588103955219274378451) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9afb8d08ad178142
  have hBridge7 : q11EdgeS005G005082P01AtanP6 = N3.frac (2979833037609626483279951029458459717468906481629309950782569137283889605031985592734022148169252058272326898095397351442874161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_55aec7e2c246cf7d
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (34635063981 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G005082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (34635063981 : Int) * (141976795675064729049351783116212525308779241020357822870636278670442629881291865614229766958616134284588103955219274378451 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (4917375402023230976940728314806456372463150793744712918638352597930526099528446200483701842646389590165596642720498726982044392673431 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G005082P01AtanDown * q11EdgeS005G005082P01AtanH0) = N3.frac (4917375402023230976940728314806456372463150793744712918638352597930526099528446200483701842646389590165596642720498726982044392673431) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (34635063981 : Int) * (2979833037609626483279951029458459717468906481629309950782569137283889605031985592734022148169252058272326898095397351442874161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (103206707910306992549913130639840568096246759369336751270234243089383489030823640555813065817313107055177982437281354308841889232766694941 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G005082P01AtanDown * q11EdgeS005G005082P01AtanP6) = N3.frac (103206707910306992549913130639840568096246759369336751270234243089383489030823640555813065817313107055177982437281354308841889232766694941) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (103206707910306992549913130639840568096246759369336751270234243089383489030823640555813065817313107055177982437281354308841889232766694941 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (103206707910306992549913130639840568096246759369336751270234243089383489030823640555813065817313107055177982437281354308841889232766694941 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G005082P01AtanDown * q11EdgeS005G005082P01AtanP6) / (13 : Rat)) = N3.frac (103206707910306992549913130639840568096246759369336751270234243089383489030823640555813065817313107055177982437281354308841889232766694941) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((4917375402023230976940728314806456372463150793744712918638352597930526099528446200483701842646389590165596642720498726982044392673431 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (103206707910306992549913130639840568096246759369336751270234243089383489030823640555813065817313107055177982437281354308841889232766694941 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (77281647147168764955896607655450472308115964993877770691813026523770406566039005459159847300230312529373010374205028201277438432778245508839724560312940306373 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G005082P01AtanDown * q11EdgeS005G005082P01AtanH0) - ((q11EdgeS005G005082P01AtanDown * q11EdgeS005G005082P01AtanP6) / (13 : Rat))) = N3.frac (77281647147168764955896607655450472308115964993877770691813026523770406566039005459159847300230312529373010374205028201277438432778245508839724560312940306373) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((4917375402023230976940728314806456372463150793744712918638352597930526099528446200483701842646389590165596642720498726982044392673431 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (103206707910306992549913130639840568096246759369336751270234243089383489030823640555813065817313107055177982437281354308841889232766694941 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (77281647147168764967249345525584241488606409364260233182400170054397449205764772198992031093620912990512447614109469977347016500879194482812332375917276749883 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G005082P01AtanDown * q11EdgeS005G005082P01AtanH0) + ((q11EdgeS005G005082P01AtanDown * q11EdgeS005G005082P01AtanP6) / (13 : Rat))) = N3.frac (77281647147168764967249345525584241488606409364260233182400170054397449205764772198992031093620912990512447614109469977347016500879194482812332375917276749883) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((17317531991 : Int) * 1099511627776 - (34635063981 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G005082P01AtanUp - q11EdgeS005G005082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((77281647147168764967249345525584241488606409364260233182400170054397449205764772198992031093620912990512447614109469977347016500879194482812332375917276749883 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (77281647149400815180725279971022083507908523272870480854405624427261746431896912992248163512006931854202844373488746233098822236249439785423023499911274225723 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G005082P01AtanDown * q11EdgeS005G005082P01AtanH0) + ((q11EdgeS005G005082P01AtanDown * q11EdgeS005G005082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G005082P01AtanUp - q11EdgeS005G005082P01AtanDown)) = N3.frac (77281647149400815180725279971022083507908523272870480854405624427261746431896912992248163512006931854202844373488746233098822236249439785423023499911274225723) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G005082P01AtanSeries.lo = N3.frac (77281647147168764955896607655450472308115964993877770691813026523770406566039005459159847300230312529373010374205028201277438432778245508839724560312940306373) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_314d98223439162e
  have hBridge52 : q11EdgeS005G005082P01AtanSeries.hi = N3.frac (77281647149400815180725279971022083507908523272870480854405624427261746431896912992248163512006931854202844373488746233098822236249439785423023499911274225723) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1125b1e739deb07d
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (77281647147168764955896607655450472308115964993877770691813026523770406566039005459159847300230312529373010374205028201277438432778245508839724560312940306373 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (77281647147168764955896607655450472308115964993877770691813026523770406566039005459159847300230312529373010374205028201277438432778245508839724560312940306373 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G005082P01AtanDown * q11EdgeS005G005082P01AtanH0) - ((q11EdgeS005G005082P01AtanDown * q11EdgeS005G005082P01AtanP6) / (13 : Rat))) = q11EdgeS005G005082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (77281647149400815180725279971022083507908523272870480854405624427261746431896912992248163512006931854202844373488746233098822236249439785423023499911274225723 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (77281647149400815180725279971022083507908523272870480854405624427261746431896912992248163512006931854202844373488746233098822236249439785423023499911274225723 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G005082P01AtanDown * q11EdgeS005G005082P01AtanH0) + ((q11EdgeS005G005082P01AtanDown * q11EdgeS005G005082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G005082P01AtanUp - q11EdgeS005G005082P01AtanDown)) = q11EdgeS005G005082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0b0888f6e5480db0 : q11EdgeS005G005082P01AtanShifted.lo = N3.frac (157979931928552890235971925226795985731819429349294364182759043129319183355345028000799238161472439286664189445243788431052637028684011885131871352697008720877200399335015093) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_00423e5e2123e02b : q11EdgeS005G005082P01AtanShifted.hi = N3.frac (157979931928765755133440762724418313934343479853469961205556286345194100533471976187649513954532864221381715792482347012903238914936763109967416897350732687429266745991249227) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P01AtanShifted_exact : atanS q11EdgeS005G005082P01AtanReduced = q11EdgeS005G005082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G005082P01AtanReduced q11EdgeS005G005082P01AtanRatio q11EdgeS005G005082P01AtanIndex q11EdgeS005G005082P01AtanSeries q11EdgeS005G005082P01AtanShifted
    q11EdgeS005G005082P01AtanIndex_exact q11EdgeS005G005082P01AtanRatio_exact q11EdgeS005G005082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G005082P01AtanSeries.lo = N3.frac (77281647147168764955896607655450472308115964993877770691813026523770406566039005459159847300230312529373010374205028201277438432778245508839724560312940306373) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_314d98223439162e
  have hBridge9 : q11EdgeS005G005082P01AtanSeries.hi = N3.frac (77281647149400815180725279971022083507908523272870480854405624427261746431896912992248163512006931854202844373488746233098822236249439785423023499911274225723) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1125b1e739deb07d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((643501108793284386802 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (77281647147168764955896607655450472308115964993877770691813026523770406566039005459159847300230312529373010374205028201277438432778245508839724560312940306373 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (157979931928552890235971925226795985731819429349294364182759043129319183355345028000799238161472439286664189445243788431052637028684011885131871352697008720877200399335015093 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G005082P01AtanSeries.lo) = N3.frac (157979931928552890235971925226795985731819429349294364182759043129319183355345028000799238161472439286664189445243788431052637028684011885131871352697008720877200399335015093) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((643501108793284386803 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (77281647149400815180725279971022083507908523272870480854405624427261746431896912992248163512006931854202844373488746233098822236249439785423023499911274225723 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (157979931928765755133440762724418313934343479853469961205556286345194100533471976187649513954532864221381715792482347012903238914936763109967416897350732687429266745991249227 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G005082P01AtanSeries.hi) = N3.frac (157979931928765755133440762724418313934343479853469961205556286345194100533471976187649513954532864221381715792482347012903238914936763109967416897350732687429266745991249227) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G005082P01AtanShifted.lo = N3.frac (157979931928552890235971925226795985731819429349294364182759043129319183355345028000799238161472439286664189445243788431052637028684011885131871352697008720877200399335015093) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b0888f6e5480db0
  have hBridge21 : q11EdgeS005G005082P01AtanShifted.hi = N3.frac (157979931928765755133440762724418313934343479853469961205556286345194100533471976187649513954532864221381715792482347012903238914936763109967416897350732687429266745991249227) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00423e5e2123e02b
  have hInt22 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (157979931928552890235971925226795985731819429349294364182759043129319183355345028000799238161472439286664189445243788431052637028684011885131871352697008720877200399335015093 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (157979931928552890235971925226795985731819429349294364182759043129319183355345028000799238161472439286664189445243788431052637028684011885131871352697008720877200399335015093 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G005082P01AtanSeries.lo) = q11EdgeS005G005082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt27 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt28 : (157979931928765755133440762724418313934343479853469961205556286345194100533471976187649513954532864221381715792482347012903238914936763109967416897350732687429266745991249227 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (157979931928765755133440762724418313934343479853469961205556286345194100533471976187649513954532864221381715792482347012903238914936763109967416897350732687429266745991249227 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G005082P01AtanSeries.hi) = q11EdgeS005G005082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G005082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5be4d1e36776674b : q11EdgeS005G005082P01AtanPositive.lo = N3.frac (157979931928552890235971925226795985731819429349294364182759043129319183355345028000799238161472439286664189445243788431052637028684011885131871352697008720877200399335015093) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c786775023c955a5 : q11EdgeS005G005082P01AtanPositive.hi = N3.frac (157979931928765755133440762724418313934343479853469961205556286345194100533471976187649513954532864221381715792482347012903238914936763109967416897350732687429266745991249227) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P01AtanPositive_exact : atanP q11EdgeS005G005082P01AtanMagnitude = q11EdgeS005G005082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G005082P01AtanMagnitude q11EdgeS005G005082P01AtanReduced q11EdgeS005G005082P01AtanShifted q11EdgeS005G005082P01AtanPositive
    q11EdgeS005G005082P01AtanReduced_exact q11EdgeS005G005082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P01AtanMagnitude = N3.frac (162075715479662771863) (202490780235000000000) := by simp only [q11EdgeS005G005082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (202490780235000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (162075715479662771863 : Int) * 1 ≤ (1 : Int) * 202490780235000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G005082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082P01AtanShifted.lo = N3.frac (157979931928552890235971925226795985731819429349294364182759043129319183355345028000799238161472439286664189445243788431052637028684011885131871352697008720877200399335015093) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b0888f6e5480db0
  have hBridge10 : q11EdgeS005G005082P01AtanShifted.hi = N3.frac (157979931928765755133440762724418313934343479853469961205556286345194100533471976187649513954532864221381715792482347012903238914936763109967416897350732687429266745991249227) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00423e5e2123e02b
  have hBridge11 : q11EdgeS005G005082P01AtanPositive.lo = N3.frac (157979931928552890235971925226795985731819429349294364182759043129319183355345028000799238161472439286664189445243788431052637028684011885131871352697008720877200399335015093) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5be4d1e36776674b
  have hBridge12 : q11EdgeS005G005082P01AtanPositive.hi = N3.frac (157979931928765755133440762724418313934343479853469961205556286345194100533471976187649513954532864221381715792482347012903238914936763109967416897350732687429266745991249227) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c786775023c955a5
  have hInt13 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt14 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt15 : (157979931928552890235971925226795985731819429349294364182759043129319183355345028000799238161472439286664189445243788431052637028684011885131871352697008720877200399335015093 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (157979931928552890235971925226795985731819429349294364182759043129319183355345028000799238161472439286664189445243788431052637028684011885131871352697008720877200399335015093 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G005082P01AtanShifted.lo = q11EdgeS005G005082P01AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt19 : (157979931928765755133440762724418313934343479853469961205556286345194100533471976187649513954532864221381715792482347012903238914936763109967416897350732687429266745991249227 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (157979931928765755133440762724418313934343479853469961205556286345194100533471976187649513954532864221381715792482347012903238914936763109967416897350732687429266745991249227 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G005082P01AtanShifted.hi = q11EdgeS005G005082P01AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G005082P01AtanValue_exact : atanI q11EdgeS005G005082P01AtanArgument = q11EdgeS005G005082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G005082P01AtanArgument q11EdgeS005G005082P01AtanMagnitude q11EdgeS005G005082P01AtanPositive q11EdgeS005G005082P01AtanValue
    q11EdgeS005G005082P01AtanMagnitude_exact q11EdgeS005G005082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P01AtanArgument = N3.frac (162075715479662771863) (202490780235000000000) := by simp only [q11EdgeS005G005082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (202490780235000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 202490780235000000000 ≤ (162075715479662771863 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G005082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082P01AtanPositive.lo = N3.frac (157979931928552890235971925226795985731819429349294364182759043129319183355345028000799238161472439286664189445243788431052637028684011885131871352697008720877200399335015093) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5be4d1e36776674b
  have hBridge10 : q11EdgeS005G005082P01AtanPositive.hi = N3.frac (157979931928765755133440762724418313934343479853469961205556286345194100533471976187649513954532864221381715792482347012903238914936763109967416897350732687429266745991249227) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c786775023c955a5
  have hInt11 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt12 : (742160566557 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) ≤ (157979931928552890235971925226795985731819429349294364182759043129319183355345028000799238161472439286664189445243788431052637028684011885131871352697008720877200399335015093 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 227588178927108771640559501086741416325786780442559288161522227859165320648148505317818257217046079495914907564636247611170218408575554668605387009720357678599672857958023168 rfl
  have hInt13 : (157979931928552890235971925226795985731819429349294364182759043129319183355345028000799238161472439286664189445243788431052637028684011885131871352697008720877200399335015093 : Int) * 1099511627776 < ((742160566557 : Int)+1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6459249537465372065383562236431923057703125849519844286533104959708245794785725356335554384256067740373490350484297465988815434455250934707602712920026321400327142041976831 rfl
  have hBridge14 : (rdn q11EdgeS005G005082P01AtanPositive.lo) = N3.frac (742160566557) 1099511627776 := root129_rdn_cert (742160566557 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((742160566559 : Int)-1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) < (157979931928765755133440762724418313934343479853469961205556286345194100533471976187649513954532864221381715792482347012903238914936763109967416897350732687429266745991249227 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 227588180374867487179769049403699038577241041622896424805470045571837097900172810266061590313269861068061458572005112933109680742853188772492930010925820746945160230471729151 rfl
  have hInt17 : (157979931928765755133440762724418313934343479853469961205556286345194100533471976187649513954532864221381715792482347012903238914936763109967416897350732687429266745991249227 : Int) * 1099511627776 ≤ (742160566559 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6459248089706656526174013919474300806248864669182707642585287247036468542761420408092221288032286168226939343115432144049353100177616830820059711714563253054839769528270848 rfl
  have hBridge18 : (rup q11EdgeS005G005082P01AtanPositive.hi) = N3.frac (742160566559) 1099511627776 := root129_rup_cert (742160566559 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G005082P01AtanValue.lo = N3.frac (742160566557) (1099511627776) := by simp only [q11EdgeS005G005082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G005082P01AtanValue.hi = N3.frac (742160566559) (1099511627776) := by simp only [q11EdgeS005G005082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (742160566557 : Int) * 1099511627776 = (742160566557 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G005082P01AtanPositive.lo) = q11EdgeS005G005082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (742160566559 : Int) * 1099511627776 = (742160566559 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G005082P01AtanPositive.hi) = q11EdgeS005G005082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G005082P01 : EV := ⟨⟨((54682574445 : Rat) / 274877906944), ((27341287223 : Rat) / 137438953472)⟩, ⟨((412761119487 : Rat) / 1099511627776), ((1612348123 : Rat) / 4294967296)⟩, ⟨((742160566557 : Rat) / 1099511627776), ((742160566559 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G005082P01AtU_exact : edge q11EdgeS005G005082P01U q11EdgeS005G005082Y = q11EdgeS005G005082P01 := by
  refine q11Edge082_exact q11EdgeS005G005082P01U q11EdgeS005G005082Y q11EdgeS005G005082P01LogArgument q11EdgeS005G005082P01AtanArgument q11EdgeS005G005082P01LogValue q11EdgeS005G005082P01AtanValue q11EdgeS005G005082P01
    q11EdgeS005G005082P01LogArgument_exact q11EdgeS005G005082P01AtanArgument_exact q11EdgeS005G005082P01LogValue_exact q11EdgeS005G005082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P01U = N3.frac (162075715479662771863) (178187898934381622500) := by simp only [q11EdgeS005G005082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (178187898934381622500 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 178187898934381622500 ≤ (162075715479662771863 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G005082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (71275159573752649 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 71275159573752649 ≤ (80996312094000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G005082P01LogValue.lo = N3.frac (412761119487) (549755813888) := by simp only [q11EdgeS005G005082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G005082P01LogValue.hi = N3.frac (1612348123) (2147483648) := by simp only [q11EdgeS005G005082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (412761119487 : Int) * (1099511627776 : Int) = (412761119487 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P01LogValue.lo) = N3.frac (412761119487) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1612348123 : Int) * (4294967296 : Int) = (1612348123 : Int) * 2 * 2147483648 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P01LogValue.hi) = N3.frac (1612348123) (4294967296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G005082P01AtanValue.lo = N3.frac (742160566557) (1099511627776) := by simp only [q11EdgeS005G005082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G005082P01AtanValue.hi = N3.frac (742160566559) (1099511627776) := by simp only [q11EdgeS005G005082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((412761119487 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-686750508289 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P01LogValue.lo) - (1 : Rat)) = N3.frac (-686750508289) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (178187898934381622500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (195919666807327313566954946560000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (162075715479662771863 : Int) * (-686750508289 : Int) * (195919666807327313566954946560000 : Int) = (-111305579986961754019225897472407 : Int) * 178187898934381622500 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P01LogValue.lo) - (1 : Rat))) = N3.frac (-111305579986961754019225897472407) (195919666807327313566954946560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (612248958772897854896734208 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (80996312094000000 : Int) * (742160566557 : Int) * (612248958772897854896734208 : Int) = (469627100568051805002796875 : Int) * 71275159573752649 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G005082Y * q11EdgeS005G005082P01AtanValue.lo) = N3.frac (469627100568051805002796875) (612248958772897854896734208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (195919666807327313566954946560000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (612248958772897854896734208 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (195919666807327313566954946560000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-111305579986961754019225897472407 : Int) * 612248958772897854896734208 + (469627100568051805002796875 : Int) * 195919666807327313566954946560000) * (195919666807327313566954946560000 : Int) = (38975092194814823581669102527593 : Int) * 195919666807327313566954946560000 * 612248958772897854896734208 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P01AtanValue.lo)) = N3.frac (38975092194814823581669102527593) (195919666807327313566954946560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1612348123 : Int) * 1 - (1 : Int) * 4294967296) * (4294967296 : Int) = (-2682619173 : Int) * 4294967296 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P01LogValue.hi) - (1 : Rat)) = N3.frac (-2682619173) (4294967296) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (178187898934381622500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (765311198466122318620917760000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (162075715479662771863 : Int) * (-2682619173 : Int) * (765311198466122318620917760000 : Int) = (-434787421823436243374008729299 : Int) * 178187898934381622500 * 4294967296 := by decide +kernel
  have hBridge67 : (q11EdgeS005G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P01LogValue.hi) - (1 : Rat))) = N3.frac (-434787421823436243374008729299) (765311198466122318620917760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (612248958772897854896734208 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (80996312094000000 : Int) * (742160566559 : Int) * (612248958772897854896734208 : Int) = (469627100569317372379265625 : Int) * 71275159573752649 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G005082Y * q11EdgeS005G005082P01AtanValue.hi) = N3.frac (469627100569317372379265625) (612248958772897854896734208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (765311198466122318620917760000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (612248958772897854896734208 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (765311198466122318620917760000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-434787421823436243374008729299 : Int) * 612248958772897854896734208 + (469627100569317372379265625 : Int) * 765311198466122318620917760000) * (765311198466122318620917760000 : Int) = (152246453888210472100073301951 : Int) * 765311198466122318620917760000 * 612248958772897854896734208 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P01AtanValue.hi)) = N3.frac (152246453888210472100073301951) (765311198466122318620917760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (195919666807327313566954946560000 : Nat) := by decide +kernel
  have hInt79 : (218730297780 : Int) * 195919666807327313566954946560000 ≤ (38975092194814823581669102527593 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (38975092194814823581669102527593 : Int) * 1099511627776 < ((218730297780 : Int)+1) * 195919666807327313566954946560000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P01AtanValue.lo))) = N3.frac (218730297780) 1099511627776 := root129_rdn_cert (218730297780 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (765311198466122318620917760000 : Nat) := by decide +kernel
  have hInt83 : ((218730297784 : Int)-1) * 765311198466122318620917760000 < (152246453888210472100073301951 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (152246453888210472100073301951 : Int) * 1099511627776 ≤ (218730297784 : Int) * 765311198466122318620917760000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P01AtanValue.hi))) = N3.frac (218730297784) 1099511627776 := root129_rup_cert (218730297784 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G005082P01.g.lo = N3.frac (54682574445) (274877906944) := by simp only [q11EdgeS005G005082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (218730297780 : Int) * 274877906944 = (54682574445 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P01AtanValue.lo))) = q11EdgeS005G005082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G005082P01.g.hi = N3.frac (27341287223) (137438953472) := by simp only [q11EdgeS005G005082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (218730297784 : Int) * 137438953472 = (27341287223 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P01AtanValue.hi))) = q11EdgeS005G005082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G005082P01.l.lo = N3.frac (412761119487) (1099511627776) := by simp only [q11EdgeS005G005082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (412761119487 : Int) * 1099511627776 = (412761119487 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P01LogValue.lo) = q11EdgeS005G005082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G005082P01.l.hi = N3.frac (1612348123) (4294967296) := by simp only [q11EdgeS005G005082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1612348123 : Int) * 4294967296 = (1612348123 : Int) * 4294967296 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P01LogValue.hi) = q11EdgeS005G005082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G005082P01.a.lo = N3.frac (742160566557) (1099511627776) := by simp only [q11EdgeS005G005082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (742160566557 : Int) * 1099511627776 = (742160566557 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G005082P01AtanValue.lo = q11EdgeS005G005082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G005082P01.a.hi = N3.frac (742160566559) (1099511627776) := by simp only [q11EdgeS005G005082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (742160566559 : Int) * 1099511627776 = (742160566559 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G005082P01AtanValue.hi = q11EdgeS005G005082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G005082P01_exact : edge (q11EdgeS005G005082X - pinnedEdge 1) q11EdgeS005G005082Y = q11EdgeS005G005082P01 := by
  rw [q11EdgeS005G005082P01U_exact]
  exact q11EdgeS005G005082P01AtU_exact

end Li2Lean.P0.Q11Data
end
