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

def q11EdgeS005G005082P05U : Rat := ((72981766012471960613 : Rat) / 178187898934381622500)
def q11EdgeS005G005082P05LogArgument : Rat := ((46328854250478274077418914917532223335769 : Rat) / 31750927326649399359278026465732506250000)
def q11EdgeS005G005082P05AtanArgument : Rat := ((72981766012471960613 : Rat) / 202490780235000000000)
theorem q11EdgeS005G005082P05U_exact : q11EdgeS005G005082X - pinnedEdge 5 = q11EdgeS005G005082P05U := by
  have hBridge1 : q11EdgeS005G005082X = N3.frac (457792355160111760601) (356375797868763245000) := by simp only [q11EdgeS005G005082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (178187898934381622500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((457792355160111760601 : Int) * 32 - (28 : Int) * 356375797868763245000) * (178187898934381622500 : Int) = (72981766012471960613 : Int) * 356375797868763245000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G005082X - pinnedEdge 5) = N3.frac (72981766012471960613) (178187898934381622500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G005082P05U = N3.frac (72981766012471960613) (178187898934381622500) := by simp only [q11EdgeS005G005082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (178187898934381622500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (178187898934381622500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (72981766012471960613 : Int) * 178187898934381622500 = (72981766012471960613 : Int) * 178187898934381622500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G005082X - pinnedEdge 5) = q11EdgeS005G005082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G005082P05LogArgument_exact : q11EdgeS005G005082P05U ^ 2 + q11EdgeS005G005082Y ^ 2 = q11EdgeS005G005082P05LogArgument := by
  have hBridge1 : q11EdgeS005G005082P05U = N3.frac (72981766012471960613) (178187898934381622500) := by simp only [q11EdgeS005G005082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (178187898934381622500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (178187898934381622500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (31750927326649399359278026465732506250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (72981766012471960613 : Int) * (72981766012471960613 : Int) * (31750927326649399359278026465732506250000 : Int) = (5326338170299207422193914917532223335769 : Int) * 178187898934381622500 * 178187898934381622500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P05U * q11EdgeS005G005082P05U) = N3.frac (5326338170299207422193914917532223335769) (31750927326649399359278026465732506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P05U ^ 2) = (q11EdgeS005G005082P05U * q11EdgeS005G005082P05U) := pow_two q11EdgeS005G005082P05U
  have hBridge8 : (q11EdgeS005G005082P05U ^ 2) = N3.frac (5326338170299207422193914917532223335769) (31750927326649399359278026465732506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((5326338170299207422193914917532223335769 : Int) * 5080148372263903897484484234517201 + (6560402572828650664836000000000000 : Int) * 31750927326649399359278026465732506250000) * (31750927326649399359278026465732506250000 : Int) = (46328854250478274077418914917532223335769 : Int) * 31750927326649399359278026465732506250000 * 5080148372263903897484484234517201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G005082P05U ^ 2) + (q11EdgeS005G005082Y ^ 2)) = N3.frac (46328854250478274077418914917532223335769) (31750927326649399359278026465732506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G005082P05LogArgument = N3.frac (46328854250478274077418914917532223335769) (31750927326649399359278026465732506250000) := by simp only [q11EdgeS005G005082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (31750927326649399359278026465732506250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (31750927326649399359278026465732506250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (46328854250478274077418914917532223335769 : Int) * 31750927326649399359278026465732506250000 = (46328854250478274077418914917532223335769 : Int) * 31750927326649399359278026465732506250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G005082P05U ^ 2) + (q11EdgeS005G005082Y ^ 2)) = q11EdgeS005G005082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G005082P05AtanArgument_exact : q11EdgeS005G005082P05U / q11EdgeS005G005082Y = q11EdgeS005G005082P05AtanArgument := by
  have hBridge1 : q11EdgeS005G005082P05U = N3.frac (72981766012471960613) (178187898934381622500) := by simp only [q11EdgeS005G005082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082Y = N3.frac (80996312094000000) (71275159573752649) := by simp only [q11EdgeS005G005082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (178187898934381622500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (202490780235000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (80996312094000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (72981766012471960613 : Int) * 71275159573752649 * (202490780235000000000 : Int) = (72981766012471960613 : Int) * 178187898934381622500 * (80996312094000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P05U / q11EdgeS005G005082Y) = N3.frac (72981766012471960613) (202490780235000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G005082P05AtanArgument = N3.frac (72981766012471960613) (202490780235000000000) := by simp only [q11EdgeS005G005082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (202490780235000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (202490780235000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (72981766012471960613 : Int) * 202490780235000000000 = (72981766012471960613 : Int) * 202490780235000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G005082P05U / q11EdgeS005G005082Y) = q11EdgeS005G005082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G005082P05LogK : Int := 1
def q11EdgeS005G005082P05LogDown : Rat := ((200541835463 : Rat) / 274877906944)
def q11EdgeS005G005082P05LogUp : Rat := ((802167341853 : Rat) / 1099511627776)
def q11EdgeS005G005082P05LogY : Rat := ((-74336071481 : Rat) / 475419742407)
theorem q11EdgeS005G005082P05LogK_exact : logRed q11EdgeS005G005082P05LogArgument = q11EdgeS005G005082P05LogK := by
  have hBridge1 : q11EdgeS005G005082P05LogArgument = N3.frac (46328854250478274077418914917532223335769) (31750927326649399359278026465732506250000) := by simp only [q11EdgeS005G005082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (31750927326649399359278026465732506250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (15387889886277223540511403348851759028329 : Int) * 46328854250478274077418914917532223335769 + (-22452991700982145825132370995007382842008 : Int) * 31750927326649399359278026465732506250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G005082P05LogArgument.num = (46328854250478274077418914917532223335769 : Int) ∧ q11EdgeS005G005082P05LogArgument.den = (31750927326649399359278026465732506250000 : Nat) := N3.canonical hInt2 (15387889886277223540511403348851759028329) (-22452991700982145825132370995007382842008) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 46328854250478274077418914917532223335769 := by decide +kernel
  have hInt6 : (46328854250478274077418914917532223335769 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 46328854250478274077418914917532223335769 = 135 := N3.log2 hInt5 hInt6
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
  have hInt21 : (46328854250478274077418914917532223335769 : Int) * 1 * (63501854653298798718556052931465012500000 : Int) = (46328854250478274077418914917532223335769 : Int) * 31750927326649399359278026465732506250000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082P05LogArgument / pow2z (1 : Int)) = N3.frac (46328854250478274077418914917532223335769) (63501854653298798718556052931465012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (46328854250478274077418914917532223335769 : Int) * 3 ≤ (4 : Int) * 63501854653298798718556052931465012500000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G005082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (63501854653298798718556052931465012500000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 63501854653298798718556052931465012500000 ≤ (46328854250478274077418914917532223335769 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G005082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G005082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G005082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 46328854250478274077418914917532223335769 : Int) - (Nat.log2 31750927326649399359278026465732506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G005082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G005082P05LogDown_exact : rdn (q11EdgeS005G005082P05LogArgument / pow2z q11EdgeS005G005082P05LogK) = q11EdgeS005G005082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G005082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G005082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G005082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P05LogArgument = N3.frac (46328854250478274077418914917532223335769) (31750927326649399359278026465732506250000) := by simp only [q11EdgeS005G005082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (31750927326649399359278026465732506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (63501854653298798718556052931465012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (46328854250478274077418914917532223335769 : Int) * 1 * (63501854653298798718556052931465012500000 : Int) = (46328854250478274077418914917532223335769 : Int) * 31750927326649399359278026465732506250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P05LogArgument / pow2z q11EdgeS005G005082P05LogK) = N3.frac (46328854250478274077418914917532223335769) (63501854653298798718556052931465012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (63501854653298798718556052931465012500000 : Nat) := by decide +kernel
  have hInt17 : (802167341852 : Int) * 63501854653298798718556052931465012500000 ≤ (46328854250478274077418914917532223335769 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (46328854250478274077418914917532223335769 : Int) * 1099511627776 < ((802167341852 : Int)+1) * 63501854653298798718556052931465012500000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G005082P05LogArgument / pow2z q11EdgeS005G005082P05LogK)) = N3.frac (802167341852) 1099511627776 := root129_rdn_cert (802167341852 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G005082P05LogDown = N3.frac (200541835463) (274877906944) := by simp only [q11EdgeS005G005082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (802167341852 : Int) * 274877906944 = (200541835463 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G005082P05LogArgument / pow2z q11EdgeS005G005082P05LogK)) = q11EdgeS005G005082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G005082P05LogUp_exact : rup (q11EdgeS005G005082P05LogArgument / pow2z q11EdgeS005G005082P05LogK) = q11EdgeS005G005082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G005082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G005082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G005082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P05LogArgument = N3.frac (46328854250478274077418914917532223335769) (31750927326649399359278026465732506250000) := by simp only [q11EdgeS005G005082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (31750927326649399359278026465732506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (63501854653298798718556052931465012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (46328854250478274077418914917532223335769 : Int) * 1 * (63501854653298798718556052931465012500000 : Int) = (46328854250478274077418914917532223335769 : Int) * 31750927326649399359278026465732506250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P05LogArgument / pow2z q11EdgeS005G005082P05LogK) = N3.frac (46328854250478274077418914917532223335769) (63501854653298798718556052931465012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (63501854653298798718556052931465012500000 : Nat) := by decide +kernel
  have hInt17 : ((802167341853 : Int)-1) * 63501854653298798718556052931465012500000 < (46328854250478274077418914917532223335769 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (46328854250478274077418914917532223335769 : Int) * 1099511627776 ≤ (802167341853 : Int) * 63501854653298798718556052931465012500000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G005082P05LogArgument / pow2z q11EdgeS005G005082P05LogK)) = N3.frac (802167341853) 1099511627776 := root129_rup_cert (802167341853 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G005082P05LogUp = N3.frac (802167341853) (1099511627776) := by simp only [q11EdgeS005G005082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (802167341853 : Int) * 1099511627776 = (802167341853 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G005082P05LogArgument / pow2z q11EdgeS005G005082P05LogK)) = q11EdgeS005G005082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G005082P05LogY_exact : logCoordinate q11EdgeS005G005082P05LogDown = q11EdgeS005G005082P05LogY := by
  have hBridge1 : q11EdgeS005G005082P05LogDown = N3.frac (200541835463) (274877906944) := by simp only [q11EdgeS005G005082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((200541835463 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-74336071481 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G005082P05LogDown - (1 : Rat)) = N3.frac (-74336071481) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((200541835463 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (475419742407 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G005082P05LogDown + (1 : Rat)) = N3.frac (475419742407) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (475419742407 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (475419742407 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-74336071481 : Int) * 274877906944 * (475419742407 : Int) = (-74336071481 : Int) * 274877906944 * (475419742407 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G005082P05LogDown - (1 : Rat)) / (q11EdgeS005G005082P05LogDown + (1 : Rat))) = N3.frac (-74336071481) (475419742407) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G005082P05LogDown = ((q11EdgeS005G005082P05LogDown - (1 : Rat)) / (q11EdgeS005G005082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G005082P05LogDown = N3.frac (-74336071481) (475419742407) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G005082P05LogY = N3.frac (-74336071481) (475419742407) := by simp only [q11EdgeS005G005082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (475419742407 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (475419742407 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-74336071481 : Int) * 475419742407 = (-74336071481 : Int) * 475419742407 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G005082P05LogDown = q11EdgeS005G005082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G005082P05LogH0 : Rat := ((32712376997093142577228846935906383186774335945102147173356470287651979388279022256470076941767772341507459980609341524 : Rat) / 32444031429656693187353951208416361467168386280870689377061406061775425632877798680870898400099786103680473798952378695)
def q11EdgeS005G005082P05LogH1 : Rat := ((48561849030586177551265032120428557882240096177150424290257858906746549542492344915806360981789 : Rat) / 143542461272134875959437607550694133986627340203566336418985256449160031722933324740580108872055)
def q11EdgeS005G005082P05LogH2 : Rat := ((129276354399258995519277439181048268603701218355010227435859362599996064 : Rat) / 635076384780840620761231258743135068934101984904459458571540816629014695)
def q11EdgeS005G005082P05LogH3 : Rat := ((572854411129354815857540156172273654888635260375 : Rat) / 3933684954992727887816745763051228108461181170477)
def q11EdgeS005G005082P05LogH4 : Rat := ((281777323320308405498932 : Rat) / 2486263246173720575690139)
def q11EdgeS005G005082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G005082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G005082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G005082P05LogP1 : Rat := ((5525851523228341533361 : Rat) / 226023931470338234153649)
def q11EdgeS005G005082P05LogP2 : Rat := ((30535035056764982348826214173463652675956321 : Rat) / 51086817597308154387230464455210754655340015201)
def q11EdgeS005G005082P05LogP3 : Rat := ((168732069980255585891423058598499388447457543567754680194200324881 : Rat) / 11546843359651647650204204704420637616983672452808353792209833029618449)
def q11EdgeS005G005082P05LogP4 : Rat := ((932388365917866448813844538470969070425685778613429277921707367282196523205531899855041 : Rat) / 2609862932220634108353411046376256981575042549155751571254277389984727849507878631646911070401)
def q11EdgeS005G005082P05LogP5 : Rat := ((5152239672047626598250227163502805610657606449995064891345018552043819712092940448143955962047942555565522801 : Rat) / 589891480539212603406435476516661117584879750561285261401116473850462284234141794197652698183632474612372250890043249)
def q11EdgeS005G005082P05LogP6 : Rat := ((28470511439821868273435057734603173588506083922202924492672657172447014312668874266447321152600002980526741421130152343885947664161 : Rat) / 133329591572331349565761396830248656351978013536808302231397520620160598717993808676888427315028241316845922618935769024936072895286521165601)
theorem q11EdgeS005G005082P05LogH6_exact : hsum (q11EdgeS005G005082P05LogY ^ 2) 6 0 = q11EdgeS005G005082P05LogH6 := by
  have hBridge1 : q11EdgeS005G005082P05LogY = N3.frac (-74336071481) (475419742407) := by simp only [q11EdgeS005G005082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (475419742407 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (475419742407 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (226023931470338234153649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-74336071481 : Int) * (-74336071481 : Int) * (226023931470338234153649 : Int) = (5525851523228341533361 : Int) * 475419742407 * 475419742407 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P05LogY * q11EdgeS005G005082P05LogY) = N3.frac (5525851523228341533361) (226023931470338234153649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P05LogY ^ 2) = (q11EdgeS005G005082P05LogY * q11EdgeS005G005082P05LogY) := pow_two q11EdgeS005G005082P05LogY
  have hBridge8 : (q11EdgeS005G005082P05LogY ^ 2) = N3.frac (5525851523228341533361) (226023931470338234153649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G005082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G005082P05LogH5_exact : hsum (q11EdgeS005G005082P05LogY ^ 2) 5 1 = q11EdgeS005G005082P05LogH5 := by
  have hBridge1 : q11EdgeS005G005082P05LogY = N3.frac (-74336071481) (475419742407) := by simp only [q11EdgeS005G005082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (475419742407 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (475419742407 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (226023931470338234153649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-74336071481 : Int) * (-74336071481 : Int) * (226023931470338234153649 : Int) = (5525851523228341533361 : Int) * 475419742407 * 475419742407 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P05LogY * q11EdgeS005G005082P05LogY) = N3.frac (5525851523228341533361) (226023931470338234153649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P05LogY ^ 2) = (q11EdgeS005G005082P05LogY * q11EdgeS005G005082P05LogY) := pow_two q11EdgeS005G005082P05LogY
  have hBridge8 : (q11EdgeS005G005082P05LogY ^ 2) = N3.frac (5525851523228341533361) (226023931470338234153649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (226023931470338234153649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5525851523228341533361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 226023931470338234153649 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P05LogY ^ 2) * q11EdgeS005G005082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G005082P05LogY ^ 2) * q11EdgeS005G005082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G005082P05LogY ^ 2) * q11EdgeS005G005082P05LogH6)) = q11EdgeS005G005082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P05LogY ^ 2) 5 0 q11EdgeS005G005082P05LogH6 q11EdgeS005G005082P05LogH5 q11EdgeS005G005082P05LogH6_exact hBridge32
theorem q11EdgeS005G005082P05LogH4_exact : hsum (q11EdgeS005G005082P05LogY ^ 2) 4 2 = q11EdgeS005G005082P05LogH4 := by
  have hBridge1 : q11EdgeS005G005082P05LogY = N3.frac (-74336071481) (475419742407) := by simp only [q11EdgeS005G005082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (475419742407 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (475419742407 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (226023931470338234153649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-74336071481 : Int) * (-74336071481 : Int) * (226023931470338234153649 : Int) = (5525851523228341533361 : Int) * 475419742407 * 475419742407 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P05LogY * q11EdgeS005G005082P05LogY) = N3.frac (5525851523228341533361) (226023931470338234153649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P05LogY ^ 2) = (q11EdgeS005G005082P05LogY * q11EdgeS005G005082P05LogY) := pow_two q11EdgeS005G005082P05LogY
  have hBridge8 : (q11EdgeS005G005082P05LogY ^ 2) = N3.frac (5525851523228341533361) (226023931470338234153649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P05LogH4 = N3.frac (281777323320308405498932) (2486263246173720575690139) := by simp only [q11EdgeS005G005082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (226023931470338234153649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2486263246173720575690139 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5525851523228341533361 : Int) * (1 : Int) * (2486263246173720575690139 : Int) = (5525851523228341533361 : Int) * 226023931470338234153649 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P05LogY ^ 2) * q11EdgeS005G005082P05LogH5) = N3.frac (5525851523228341533361) (2486263246173720575690139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2486263246173720575690139 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2486263246173720575690139 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2486263246173720575690139 + (5525851523228341533361 : Int) * 9) * (2486263246173720575690139 : Int) = (281777323320308405498932 : Int) * 9 * 2486263246173720575690139 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G005082P05LogY ^ 2) * q11EdgeS005G005082P05LogH5)) = N3.frac (281777323320308405498932) (2486263246173720575690139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2486263246173720575690139 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2486263246173720575690139 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (281777323320308405498932 : Int) * 2486263246173720575690139 = (281777323320308405498932 : Int) * 2486263246173720575690139 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G005082P05LogY ^ 2) * q11EdgeS005G005082P05LogH5)) = q11EdgeS005G005082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P05LogY ^ 2) 4 1 q11EdgeS005G005082P05LogH5 q11EdgeS005G005082P05LogH4 q11EdgeS005G005082P05LogH5_exact hBridge32
theorem q11EdgeS005G005082P05LogH3_exact : hsum (q11EdgeS005G005082P05LogY ^ 2) 3 3 = q11EdgeS005G005082P05LogH3 := by
  have hBridge1 : q11EdgeS005G005082P05LogY = N3.frac (-74336071481) (475419742407) := by simp only [q11EdgeS005G005082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (475419742407 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (475419742407 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (226023931470338234153649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-74336071481 : Int) * (-74336071481 : Int) * (226023931470338234153649 : Int) = (5525851523228341533361 : Int) * 475419742407 * 475419742407 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P05LogY * q11EdgeS005G005082P05LogY) = N3.frac (5525851523228341533361) (226023931470338234153649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P05LogY ^ 2) = (q11EdgeS005G005082P05LogY * q11EdgeS005G005082P05LogY) := pow_two q11EdgeS005G005082P05LogY
  have hBridge8 : (q11EdgeS005G005082P05LogY ^ 2) = N3.frac (5525851523228341533361) (226023931470338234153649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P05LogH3 = N3.frac (572854411129354815857540156172273654888635260375) (3933684954992727887816745763051228108461181170477) := by simp only [q11EdgeS005G005082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P05LogH4 = N3.frac (281777323320308405498932) (2486263246173720575690139) := by simp only [q11EdgeS005G005082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (226023931470338234153649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2486263246173720575690139 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (561954993570389698259535109007318301208740167211 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5525851523228341533361 : Int) * (281777323320308405498932 : Int) * (561954993570389698259535109007318301208740167211 : Int) = (1557059651280731085429292452136479097127870452 : Int) * 226023931470338234153649 * 2486263246173720575690139 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P05LogY ^ 2) * q11EdgeS005G005082P05LogH4) = N3.frac (1557059651280731085429292452136479097127870452) (561954993570389698259535109007318301208740167211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (561954993570389698259535109007318301208740167211 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3933684954992727887816745763051228108461181170477 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 561954993570389698259535109007318301208740167211 + (1557059651280731085429292452136479097127870452 : Int) * 7) * (3933684954992727887816745763051228108461181170477 : Int) = (572854411129354815857540156172273654888635260375 : Int) * 7 * 561954993570389698259535109007318301208740167211 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G005082P05LogY ^ 2) * q11EdgeS005G005082P05LogH4)) = N3.frac (572854411129354815857540156172273654888635260375) (3933684954992727887816745763051228108461181170477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3933684954992727887816745763051228108461181170477 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3933684954992727887816745763051228108461181170477 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (572854411129354815857540156172273654888635260375 : Int) * 3933684954992727887816745763051228108461181170477 = (572854411129354815857540156172273654888635260375 : Int) * 3933684954992727887816745763051228108461181170477 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G005082P05LogY ^ 2) * q11EdgeS005G005082P05LogH4)) = q11EdgeS005G005082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P05LogY ^ 2) 3 2 q11EdgeS005G005082P05LogH4 q11EdgeS005G005082P05LogH3 q11EdgeS005G005082P05LogH4_exact hBridge32
theorem q11EdgeS005G005082P05LogH2_exact : hsum (q11EdgeS005G005082P05LogY ^ 2) 2 4 = q11EdgeS005G005082P05LogH2 := by
  have hBridge1 : q11EdgeS005G005082P05LogY = N3.frac (-74336071481) (475419742407) := by simp only [q11EdgeS005G005082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (475419742407 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (475419742407 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (226023931470338234153649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-74336071481 : Int) * (-74336071481 : Int) * (226023931470338234153649 : Int) = (5525851523228341533361 : Int) * 475419742407 * 475419742407 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P05LogY * q11EdgeS005G005082P05LogY) = N3.frac (5525851523228341533361) (226023931470338234153649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P05LogY ^ 2) = (q11EdgeS005G005082P05LogY * q11EdgeS005G005082P05LogY) := pow_two q11EdgeS005G005082P05LogY
  have hBridge8 : (q11EdgeS005G005082P05LogY ^ 2) = N3.frac (5525851523228341533361) (226023931470338234153649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P05LogH2 = N3.frac (129276354399258995519277439181048268603701218355010227435859362599996064) (635076384780840620761231258743135068934101984904459458571540816629014695) := by simp only [q11EdgeS005G005082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P05LogH3 = N3.frac (572854411129354815857540156172273654888635260375) (3933684954992727887816745763051228108461181170477) := by simp only [q11EdgeS005G005082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (226023931470338234153649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3933684954992727887816745763051228108461181170477 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (127015276956168124152246251748627013786820396980891891714308163325802939 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5525851523228341533361 : Int) * (572854411129354815857540156172273654888635260375 : Int) * (127015276956168124152246251748627013786820396980891891714308163325802939 : Int) = (452215488618174273406237486484250963376164274823667144310239854838625 : Int) * 226023931470338234153649 * 3933684954992727887816745763051228108461181170477 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P05LogY ^ 2) * q11EdgeS005G005082P05LogH3) = N3.frac (452215488618174273406237486484250963376164274823667144310239854838625) (127015276956168124152246251748627013786820396980891891714308163325802939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (127015276956168124152246251748627013786820396980891891714308163325802939 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (635076384780840620761231258743135068934101984904459458571540816629014695 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 127015276956168124152246251748627013786820396980891891714308163325802939 + (452215488618174273406237486484250963376164274823667144310239854838625 : Int) * 5) * (635076384780840620761231258743135068934101984904459458571540816629014695 : Int) = (129276354399258995519277439181048268603701218355010227435859362599996064 : Int) * 5 * 127015276956168124152246251748627013786820396980891891714308163325802939 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G005082P05LogY ^ 2) * q11EdgeS005G005082P05LogH3)) = N3.frac (129276354399258995519277439181048268603701218355010227435859362599996064) (635076384780840620761231258743135068934101984904459458571540816629014695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (635076384780840620761231258743135068934101984904459458571540816629014695 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (635076384780840620761231258743135068934101984904459458571540816629014695 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (129276354399258995519277439181048268603701218355010227435859362599996064 : Int) * 635076384780840620761231258743135068934101984904459458571540816629014695 = (129276354399258995519277439181048268603701218355010227435859362599996064 : Int) * 635076384780840620761231258743135068934101984904459458571540816629014695 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G005082P05LogY ^ 2) * q11EdgeS005G005082P05LogH3)) = q11EdgeS005G005082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P05LogY ^ 2) 2 3 q11EdgeS005G005082P05LogH3 q11EdgeS005G005082P05LogH2 q11EdgeS005G005082P05LogH3_exact hBridge32
theorem q11EdgeS005G005082P05LogH1_exact : hsum (q11EdgeS005G005082P05LogY ^ 2) 1 5 = q11EdgeS005G005082P05LogH1 := by
  have hBridge1 : q11EdgeS005G005082P05LogY = N3.frac (-74336071481) (475419742407) := by simp only [q11EdgeS005G005082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (475419742407 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (475419742407 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (226023931470338234153649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-74336071481 : Int) * (-74336071481 : Int) * (226023931470338234153649 : Int) = (5525851523228341533361 : Int) * 475419742407 * 475419742407 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P05LogY * q11EdgeS005G005082P05LogY) = N3.frac (5525851523228341533361) (226023931470338234153649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P05LogY ^ 2) = (q11EdgeS005G005082P05LogY * q11EdgeS005G005082P05LogY) := pow_two q11EdgeS005G005082P05LogY
  have hBridge8 : (q11EdgeS005G005082P05LogY ^ 2) = N3.frac (5525851523228341533361) (226023931470338234153649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P05LogH1 = N3.frac (48561849030586177551265032120428557882240096177150424290257858906746549542492344915806360981789) (143542461272134875959437607550694133986627340203566336418985256449160031722933324740580108872055) := by simp only [q11EdgeS005G005082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P05LogH2 = N3.frac (129276354399258995519277439181048268603701218355010227435859362599996064) (635076384780840620761231258743135068934101984904459458571540816629014695) := by simp only [q11EdgeS005G005082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (226023931470338234153649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (635076384780840620761231258743135068934101984904459458571540816629014695 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (143542461272134875959437607550694133986627340203566336418985256449160031722933324740580108872055 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5525851523228341533361 : Int) * (129276354399258995519277439181048268603701218355010227435859362599996064 : Int) * (143542461272134875959437607550694133986627340203566336418985256449160031722933324740580108872055 : Int) = (714361939874552231452496270197179886697649442628312150596106757026538968181236668946324691104 : Int) * 226023931470338234153649 * 635076384780840620761231258743135068934101984904459458571540816629014695 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P05LogY ^ 2) * q11EdgeS005G005082P05LogH2) = N3.frac (714361939874552231452496270197179886697649442628312150596106757026538968181236668946324691104) (143542461272134875959437607550694133986627340203566336418985256449160031722933324740580108872055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (143542461272134875959437607550694133986627340203566336418985256449160031722933324740580108872055 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (143542461272134875959437607550694133986627340203566336418985256449160031722933324740580108872055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 143542461272134875959437607550694133986627340203566336418985256449160031722933324740580108872055 + (714361939874552231452496270197179886697649442628312150596106757026538968181236668946324691104 : Int) * 3) * (143542461272134875959437607550694133986627340203566336418985256449160031722933324740580108872055 : Int) = (48561849030586177551265032120428557882240096177150424290257858906746549542492344915806360981789 : Int) * 3 * 143542461272134875959437607550694133986627340203566336418985256449160031722933324740580108872055 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G005082P05LogY ^ 2) * q11EdgeS005G005082P05LogH2)) = N3.frac (48561849030586177551265032120428557882240096177150424290257858906746549542492344915806360981789) (143542461272134875959437607550694133986627340203566336418985256449160031722933324740580108872055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (143542461272134875959437607550694133986627340203566336418985256449160031722933324740580108872055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (143542461272134875959437607550694133986627340203566336418985256449160031722933324740580108872055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (48561849030586177551265032120428557882240096177150424290257858906746549542492344915806360981789 : Int) * 143542461272134875959437607550694133986627340203566336418985256449160031722933324740580108872055 = (48561849030586177551265032120428557882240096177150424290257858906746549542492344915806360981789 : Int) * 143542461272134875959437607550694133986627340203566336418985256449160031722933324740580108872055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G005082P05LogY ^ 2) * q11EdgeS005G005082P05LogH2)) = q11EdgeS005G005082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P05LogY ^ 2) 1 4 q11EdgeS005G005082P05LogH2 q11EdgeS005G005082P05LogH1 q11EdgeS005G005082P05LogH2_exact hBridge32
theorem q11EdgeS005G005082P05LogH0_exact : hsum (q11EdgeS005G005082P05LogY ^ 2) 0 6 = q11EdgeS005G005082P05LogH0 := by
  have hBridge1 : q11EdgeS005G005082P05LogY = N3.frac (-74336071481) (475419742407) := by simp only [q11EdgeS005G005082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (475419742407 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (475419742407 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (226023931470338234153649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-74336071481 : Int) * (-74336071481 : Int) * (226023931470338234153649 : Int) = (5525851523228341533361 : Int) * 475419742407 * 475419742407 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P05LogY * q11EdgeS005G005082P05LogY) = N3.frac (5525851523228341533361) (226023931470338234153649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P05LogY ^ 2) = (q11EdgeS005G005082P05LogY * q11EdgeS005G005082P05LogY) := pow_two q11EdgeS005G005082P05LogY
  have hBridge8 : (q11EdgeS005G005082P05LogY ^ 2) = N3.frac (5525851523228341533361) (226023931470338234153649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P05LogH0 = N3.frac (32712376997093142577228846935906383186774335945102147173356470287651979388279022256470076941767772341507459980609341524) (32444031429656693187353951208416361467168386280870689377061406061775425632877798680870898400099786103680473798952378695) := by simp only [q11EdgeS005G005082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P05LogH1 = N3.frac (48561849030586177551265032120428557882240096177150424290257858906746549542492344915806360981789) (143542461272134875959437607550694133986627340203566336418985256449160031722933324740580108872055) := by simp only [q11EdgeS005G005082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (226023931470338234153649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (143542461272134875959437607550694133986627340203566336418985256449160031722933324740580108872055 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (32444031429656693187353951208416361467168386280870689377061406061775425632877798680870898400099786103680473798952378695 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5525851523228341533361 : Int) * (48561849030586177551265032120428557882240096177150424290257858906746549542492344915806360981789 : Int) * (32444031429656693187353951208416361467168386280870689377061406061775425632877798680870898400099786103680473798952378695 : Int) = (268345567436449389874895727490021719605949664231457796295064225876553755401223575599178541667986237826986181656962829 : Int) * 226023931470338234153649 * 143542461272134875959437607550694133986627340203566336418985256449160031722933324740580108872055 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P05LogY ^ 2) * q11EdgeS005G005082P05LogH1) = N3.frac (268345567436449389874895727490021719605949664231457796295064225876553755401223575599178541667986237826986181656962829) (32444031429656693187353951208416361467168386280870689377061406061775425632877798680870898400099786103680473798952378695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (32444031429656693187353951208416361467168386280870689377061406061775425632877798680870898400099786103680473798952378695 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (32444031429656693187353951208416361467168386280870689377061406061775425632877798680870898400099786103680473798952378695 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 32444031429656693187353951208416361467168386280870689377061406061775425632877798680870898400099786103680473798952378695 + (268345567436449389874895727490021719605949664231457796295064225876553755401223575599178541667986237826986181656962829 : Int) * 1) * (32444031429656693187353951208416361467168386280870689377061406061775425632877798680870898400099786103680473798952378695 : Int) = (32712376997093142577228846935906383186774335945102147173356470287651979388279022256470076941767772341507459980609341524 : Int) * 1 * 32444031429656693187353951208416361467168386280870689377061406061775425632877798680870898400099786103680473798952378695 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G005082P05LogY ^ 2) * q11EdgeS005G005082P05LogH1)) = N3.frac (32712376997093142577228846935906383186774335945102147173356470287651979388279022256470076941767772341507459980609341524) (32444031429656693187353951208416361467168386280870689377061406061775425632877798680870898400099786103680473798952378695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32444031429656693187353951208416361467168386280870689377061406061775425632877798680870898400099786103680473798952378695 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (32444031429656693187353951208416361467168386280870689377061406061775425632877798680870898400099786103680473798952378695 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (32712376997093142577228846935906383186774335945102147173356470287651979388279022256470076941767772341507459980609341524 : Int) * 32444031429656693187353951208416361467168386280870689377061406061775425632877798680870898400099786103680473798952378695 = (32712376997093142577228846935906383186774335945102147173356470287651979388279022256470076941767772341507459980609341524 : Int) * 32444031429656693187353951208416361467168386280870689377061406061775425632877798680870898400099786103680473798952378695 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G005082P05LogY ^ 2) * q11EdgeS005G005082P05LogH1)) = q11EdgeS005G005082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P05LogY ^ 2) 0 5 q11EdgeS005G005082P05LogH1 q11EdgeS005G005082P05LogH0 q11EdgeS005G005082P05LogH1_exact hBridge32
theorem q11EdgeS005G005082P05LogP0_exact : (q11EdgeS005G005082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G005082P05LogP0 := by
  have hBridge1 : q11EdgeS005G005082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G005082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G005082P05LogP1_exact : (q11EdgeS005G005082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G005082P05LogP1 := by
  have hBridge1 : q11EdgeS005G005082P05LogP1 = N3.frac (5525851523228341533361) (226023931470338234153649) := by simp only [q11EdgeS005G005082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P05LogY = N3.frac (-74336071481) (475419742407) := by simp only [q11EdgeS005G005082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (475419742407 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (475419742407 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (226023931470338234153649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-74336071481 : Int) * (-74336071481 : Int) * (226023931470338234153649 : Int) = (5525851523228341533361 : Int) * 475419742407 * 475419742407 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P05LogY * q11EdgeS005G005082P05LogY) = N3.frac (5525851523228341533361) (226023931470338234153649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P05LogY ^ 2) = (q11EdgeS005G005082P05LogY * q11EdgeS005G005082P05LogY) := pow_two q11EdgeS005G005082P05LogY
  have hBridge10 : (q11EdgeS005G005082P05LogY ^ 2) = N3.frac (5525851523228341533361) (226023931470338234153649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (226023931470338234153649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (226023931470338234153649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (5525851523228341533361 : Int) * (226023931470338234153649 : Int) = (5525851523228341533361 : Int) * 1 * 226023931470338234153649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P05LogP0 * (q11EdgeS005G005082P05LogY ^ 2)) = N3.frac (5525851523228341533361) (226023931470338234153649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (226023931470338234153649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (226023931470338234153649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5525851523228341533361 : Int) * 226023931470338234153649 = (5525851523228341533361 : Int) * 226023931470338234153649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P05LogP0 * (q11EdgeS005G005082P05LogY ^ 2)) = q11EdgeS005G005082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P05LogY ^ 2) 0 q11EdgeS005G005082P05LogP0 q11EdgeS005G005082P05LogP1 q11EdgeS005G005082P05LogP0_exact hBridge19
theorem q11EdgeS005G005082P05LogP2_exact : (q11EdgeS005G005082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G005082P05LogP2 := by
  have hBridge1 : q11EdgeS005G005082P05LogP2 = N3.frac (30535035056764982348826214173463652675956321) (51086817597308154387230464455210754655340015201) := by simp only [q11EdgeS005G005082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P05LogP1 = N3.frac (5525851523228341533361) (226023931470338234153649) := by simp only [q11EdgeS005G005082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P05LogY = N3.frac (-74336071481) (475419742407) := by simp only [q11EdgeS005G005082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (475419742407 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (475419742407 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (226023931470338234153649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-74336071481 : Int) * (-74336071481 : Int) * (226023931470338234153649 : Int) = (5525851523228341533361 : Int) * 475419742407 * 475419742407 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P05LogY * q11EdgeS005G005082P05LogY) = N3.frac (5525851523228341533361) (226023931470338234153649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P05LogY ^ 2) = (q11EdgeS005G005082P05LogY * q11EdgeS005G005082P05LogY) := pow_two q11EdgeS005G005082P05LogY
  have hBridge10 : (q11EdgeS005G005082P05LogY ^ 2) = N3.frac (5525851523228341533361) (226023931470338234153649) := hBridge9.trans hBridge8
  have hInt11 : (226023931470338234153649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (226023931470338234153649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (51086817597308154387230464455210754655340015201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5525851523228341533361 : Int) * (5525851523228341533361 : Int) * (51086817597308154387230464455210754655340015201 : Int) = (30535035056764982348826214173463652675956321 : Int) * 226023931470338234153649 * 226023931470338234153649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P05LogP1 * (q11EdgeS005G005082P05LogY ^ 2)) = N3.frac (30535035056764982348826214173463652675956321) (51086817597308154387230464455210754655340015201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51086817597308154387230464455210754655340015201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (51086817597308154387230464455210754655340015201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (30535035056764982348826214173463652675956321 : Int) * 51086817597308154387230464455210754655340015201 = (30535035056764982348826214173463652675956321 : Int) * 51086817597308154387230464455210754655340015201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P05LogP1 * (q11EdgeS005G005082P05LogY ^ 2)) = q11EdgeS005G005082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P05LogY ^ 2) 1 q11EdgeS005G005082P05LogP1 q11EdgeS005G005082P05LogP2 q11EdgeS005G005082P05LogP1_exact hBridge19
theorem q11EdgeS005G005082P05LogP3_exact : (q11EdgeS005G005082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G005082P05LogP3 := by
  have hBridge1 : q11EdgeS005G005082P05LogP3 = N3.frac (168732069980255585891423058598499388447457543567754680194200324881) (11546843359651647650204204704420637616983672452808353792209833029618449) := by simp only [q11EdgeS005G005082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P05LogP2 = N3.frac (30535035056764982348826214173463652675956321) (51086817597308154387230464455210754655340015201) := by simp only [q11EdgeS005G005082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P05LogY = N3.frac (-74336071481) (475419742407) := by simp only [q11EdgeS005G005082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (475419742407 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (475419742407 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (226023931470338234153649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-74336071481 : Int) * (-74336071481 : Int) * (226023931470338234153649 : Int) = (5525851523228341533361 : Int) * 475419742407 * 475419742407 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P05LogY * q11EdgeS005G005082P05LogY) = N3.frac (5525851523228341533361) (226023931470338234153649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P05LogY ^ 2) = (q11EdgeS005G005082P05LogY * q11EdgeS005G005082P05LogY) := pow_two q11EdgeS005G005082P05LogY
  have hBridge10 : (q11EdgeS005G005082P05LogY ^ 2) = N3.frac (5525851523228341533361) (226023931470338234153649) := hBridge9.trans hBridge8
  have hInt11 : (51086817597308154387230464455210754655340015201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (226023931470338234153649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11546843359651647650204204704420637616983672452808353792209833029618449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (30535035056764982348826214173463652675956321 : Int) * (5525851523228341533361 : Int) * (11546843359651647650204204704420637616983672452808353792209833029618449 : Int) = (168732069980255585891423058598499388447457543567754680194200324881 : Int) * 51086817597308154387230464455210754655340015201 * 226023931470338234153649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P05LogP2 * (q11EdgeS005G005082P05LogY ^ 2)) = N3.frac (168732069980255585891423058598499388447457543567754680194200324881) (11546843359651647650204204704420637616983672452808353792209833029618449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11546843359651647650204204704420637616983672452808353792209833029618449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11546843359651647650204204704420637616983672452808353792209833029618449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (168732069980255585891423058598499388447457543567754680194200324881 : Int) * 11546843359651647650204204704420637616983672452808353792209833029618449 = (168732069980255585891423058598499388447457543567754680194200324881 : Int) * 11546843359651647650204204704420637616983672452808353792209833029618449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P05LogP2 * (q11EdgeS005G005082P05LogY ^ 2)) = q11EdgeS005G005082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P05LogY ^ 2) 2 q11EdgeS005G005082P05LogP2 q11EdgeS005G005082P05LogP3 q11EdgeS005G005082P05LogP2_exact hBridge19
theorem q11EdgeS005G005082P05LogP4_exact : (q11EdgeS005G005082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G005082P05LogP4 := by
  have hBridge1 : q11EdgeS005G005082P05LogP4 = N3.frac (932388365917866448813844538470969070425685778613429277921707367282196523205531899855041) (2609862932220634108353411046376256981575042549155751571254277389984727849507878631646911070401) := by simp only [q11EdgeS005G005082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P05LogP3 = N3.frac (168732069980255585891423058598499388447457543567754680194200324881) (11546843359651647650204204704420637616983672452808353792209833029618449) := by simp only [q11EdgeS005G005082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P05LogY = N3.frac (-74336071481) (475419742407) := by simp only [q11EdgeS005G005082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (475419742407 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (475419742407 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (226023931470338234153649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-74336071481 : Int) * (-74336071481 : Int) * (226023931470338234153649 : Int) = (5525851523228341533361 : Int) * 475419742407 * 475419742407 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P05LogY * q11EdgeS005G005082P05LogY) = N3.frac (5525851523228341533361) (226023931470338234153649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P05LogY ^ 2) = (q11EdgeS005G005082P05LogY * q11EdgeS005G005082P05LogY) := pow_two q11EdgeS005G005082P05LogY
  have hBridge10 : (q11EdgeS005G005082P05LogY ^ 2) = N3.frac (5525851523228341533361) (226023931470338234153649) := hBridge9.trans hBridge8
  have hInt11 : (11546843359651647650204204704420637616983672452808353792209833029618449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (226023931470338234153649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2609862932220634108353411046376256981575042549155751571254277389984727849507878631646911070401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (168732069980255585891423058598499388447457543567754680194200324881 : Int) * (5525851523228341533361 : Int) * (2609862932220634108353411046376256981575042549155751571254277389984727849507878631646911070401 : Int) = (932388365917866448813844538470969070425685778613429277921707367282196523205531899855041 : Int) * 11546843359651647650204204704420637616983672452808353792209833029618449 * 226023931470338234153649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P05LogP3 * (q11EdgeS005G005082P05LogY ^ 2)) = N3.frac (932388365917866448813844538470969070425685778613429277921707367282196523205531899855041) (2609862932220634108353411046376256981575042549155751571254277389984727849507878631646911070401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2609862932220634108353411046376256981575042549155751571254277389984727849507878631646911070401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2609862932220634108353411046376256981575042549155751571254277389984727849507878631646911070401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (932388365917866448813844538470969070425685778613429277921707367282196523205531899855041 : Int) * 2609862932220634108353411046376256981575042549155751571254277389984727849507878631646911070401 = (932388365917866448813844538470969070425685778613429277921707367282196523205531899855041 : Int) * 2609862932220634108353411046376256981575042549155751571254277389984727849507878631646911070401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P05LogP3 * (q11EdgeS005G005082P05LogY ^ 2)) = q11EdgeS005G005082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P05LogY ^ 2) 3 q11EdgeS005G005082P05LogP3 q11EdgeS005G005082P05LogP4 q11EdgeS005G005082P05LogP3_exact hBridge19
theorem q11EdgeS005G005082P05LogP5_exact : (q11EdgeS005G005082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G005082P05LogP5 := by
  have hBridge1 : q11EdgeS005G005082P05LogP5 = N3.frac (5152239672047626598250227163502805610657606449995064891345018552043819712092940448143955962047942555565522801) (589891480539212603406435476516661117584879750561285261401116473850462284234141794197652698183632474612372250890043249) := by simp only [q11EdgeS005G005082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P05LogP4 = N3.frac (932388365917866448813844538470969070425685778613429277921707367282196523205531899855041) (2609862932220634108353411046376256981575042549155751571254277389984727849507878631646911070401) := by simp only [q11EdgeS005G005082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P05LogY = N3.frac (-74336071481) (475419742407) := by simp only [q11EdgeS005G005082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (475419742407 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (475419742407 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (226023931470338234153649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-74336071481 : Int) * (-74336071481 : Int) * (226023931470338234153649 : Int) = (5525851523228341533361 : Int) * 475419742407 * 475419742407 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P05LogY * q11EdgeS005G005082P05LogY) = N3.frac (5525851523228341533361) (226023931470338234153649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P05LogY ^ 2) = (q11EdgeS005G005082P05LogY * q11EdgeS005G005082P05LogY) := pow_two q11EdgeS005G005082P05LogY
  have hBridge10 : (q11EdgeS005G005082P05LogY ^ 2) = N3.frac (5525851523228341533361) (226023931470338234153649) := hBridge9.trans hBridge8
  have hInt11 : (2609862932220634108353411046376256981575042549155751571254277389984727849507878631646911070401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (226023931470338234153649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (589891480539212603406435476516661117584879750561285261401116473850462284234141794197652698183632474612372250890043249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (932388365917866448813844538470969070425685778613429277921707367282196523205531899855041 : Int) * (5525851523228341533361 : Int) * (589891480539212603406435476516661117584879750561285261401116473850462284234141794197652698183632474612372250890043249 : Int) = (5152239672047626598250227163502805610657606449995064891345018552043819712092940448143955962047942555565522801 : Int) * 2609862932220634108353411046376256981575042549155751571254277389984727849507878631646911070401 * 226023931470338234153649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P05LogP4 * (q11EdgeS005G005082P05LogY ^ 2)) = N3.frac (5152239672047626598250227163502805610657606449995064891345018552043819712092940448143955962047942555565522801) (589891480539212603406435476516661117584879750561285261401116473850462284234141794197652698183632474612372250890043249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (589891480539212603406435476516661117584879750561285261401116473850462284234141794197652698183632474612372250890043249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (589891480539212603406435476516661117584879750561285261401116473850462284234141794197652698183632474612372250890043249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5152239672047626598250227163502805610657606449995064891345018552043819712092940448143955962047942555565522801 : Int) * 589891480539212603406435476516661117584879750561285261401116473850462284234141794197652698183632474612372250890043249 = (5152239672047626598250227163502805610657606449995064891345018552043819712092940448143955962047942555565522801 : Int) * 589891480539212603406435476516661117584879750561285261401116473850462284234141794197652698183632474612372250890043249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P05LogP4 * (q11EdgeS005G005082P05LogY ^ 2)) = q11EdgeS005G005082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P05LogY ^ 2) 4 q11EdgeS005G005082P05LogP4 q11EdgeS005G005082P05LogP5 q11EdgeS005G005082P05LogP4_exact hBridge19
theorem q11EdgeS005G005082P05LogP6_exact : (q11EdgeS005G005082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G005082P05LogP6 := by
  have hBridge1 : q11EdgeS005G005082P05LogP6 = N3.frac (28470511439821868273435057734603173588506083922202924492672657172447014312668874266447321152600002980526741421130152343885947664161) (133329591572331349565761396830248656351978013536808302231397520620160598717993808676888427315028241316845922618935769024936072895286521165601) := by simp only [q11EdgeS005G005082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P05LogP5 = N3.frac (5152239672047626598250227163502805610657606449995064891345018552043819712092940448143955962047942555565522801) (589891480539212603406435476516661117584879750561285261401116473850462284234141794197652698183632474612372250890043249) := by simp only [q11EdgeS005G005082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P05LogY = N3.frac (-74336071481) (475419742407) := by simp only [q11EdgeS005G005082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (475419742407 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (475419742407 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (226023931470338234153649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-74336071481 : Int) * (-74336071481 : Int) * (226023931470338234153649 : Int) = (5525851523228341533361 : Int) * 475419742407 * 475419742407 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P05LogY * q11EdgeS005G005082P05LogY) = N3.frac (5525851523228341533361) (226023931470338234153649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P05LogY ^ 2) = (q11EdgeS005G005082P05LogY * q11EdgeS005G005082P05LogY) := pow_two q11EdgeS005G005082P05LogY
  have hBridge10 : (q11EdgeS005G005082P05LogY ^ 2) = N3.frac (5525851523228341533361) (226023931470338234153649) := hBridge9.trans hBridge8
  have hInt11 : (589891480539212603406435476516661117584879750561285261401116473850462284234141794197652698183632474612372250890043249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (226023931470338234153649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (133329591572331349565761396830248656351978013536808302231397520620160598717993808676888427315028241316845922618935769024936072895286521165601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5152239672047626598250227163502805610657606449995064891345018552043819712092940448143955962047942555565522801 : Int) * (5525851523228341533361 : Int) * (133329591572331349565761396830248656351978013536808302231397520620160598717993808676888427315028241316845922618935769024936072895286521165601 : Int) = (28470511439821868273435057734603173588506083922202924492672657172447014312668874266447321152600002980526741421130152343885947664161 : Int) * 589891480539212603406435476516661117584879750561285261401116473850462284234141794197652698183632474612372250890043249 * 226023931470338234153649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P05LogP5 * (q11EdgeS005G005082P05LogY ^ 2)) = N3.frac (28470511439821868273435057734603173588506083922202924492672657172447014312668874266447321152600002980526741421130152343885947664161) (133329591572331349565761396830248656351978013536808302231397520620160598717993808676888427315028241316845922618935769024936072895286521165601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (133329591572331349565761396830248656351978013536808302231397520620160598717993808676888427315028241316845922618935769024936072895286521165601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (133329591572331349565761396830248656351978013536808302231397520620160598717993808676888427315028241316845922618935769024936072895286521165601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (28470511439821868273435057734603173588506083922202924492672657172447014312668874266447321152600002980526741421130152343885947664161 : Int) * 133329591572331349565761396830248656351978013536808302231397520620160598717993808676888427315028241316845922618935769024936072895286521165601 = (28470511439821868273435057734603173588506083922202924492672657172447014312668874266447321152600002980526741421130152343885947664161 : Int) * 133329591572331349565761396830248656351978013536808302231397520620160598717993808676888427315028241316845922618935769024936072895286521165601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P05LogP5 * (q11EdgeS005G005082P05LogY ^ 2)) = q11EdgeS005G005082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P05LogY ^ 2) 5 q11EdgeS005G005082P05LogP5 q11EdgeS005G005082P05LogP6 q11EdgeS005G005082P05LogP5_exact hBridge19
def q11EdgeS005G005082P05LogPositive : QI := ⟨((103860703115 : Rat) / 274877906944), ((103860703153 : Rat) / 274877906944)⟩
theorem q11EdgeS005G005082P05LogPositive_exact : logPos q11EdgeS005G005082P05LogArgument q11EdgeS005G005082P05LogK = q11EdgeS005G005082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G005082P05LogArgument q11EdgeS005G005082P05LogK q11EdgeS005G005082P05LogDown q11EdgeS005G005082P05LogUp q11EdgeS005G005082P05LogY q11EdgeS005G005082P05LogH0 q11EdgeS005G005082P05LogP6 q11EdgeS005G005082P05LogPositive
    q11EdgeS005G005082P05LogDown_exact q11EdgeS005G005082P05LogUp_exact q11EdgeS005G005082P05LogY_exact q11EdgeS005G005082P05LogH0_exact q11EdgeS005G005082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P05LogDown = N3.frac (200541835463) (274877906944) := by simp only [q11EdgeS005G005082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G005082P05LogUp = N3.frac (802167341853) (1099511627776) := by simp only [q11EdgeS005G005082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G005082P05LogY = N3.frac (-74336071481) (475419742407) := by simp only [q11EdgeS005G005082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G005082P05LogH0 = N3.frac (32712376997093142577228846935906383186774335945102147173356470287651979388279022256470076941767772341507459980609341524) (32444031429656693187353951208416361467168386280870689377061406061775425632877798680870898400099786103680473798952378695) := by simp only [q11EdgeS005G005082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G005082P05LogP6 = N3.frac (28470511439821868273435057734603173588506083922202924492672657172447014312668874266447321152600002980526741421130152343885947664161) (133329591572331349565761396830248656351978013536808302231397520620160598717993808676888427315028241316845922618935769024936072895286521165601) := by simp only [q11EdgeS005G005082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (200541835463 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G005082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (475419742407 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-74336071481 : Int) * 1 < (0 : Int) * 475419742407 := by decide +kernel
  have hBridge16 : q11EdgeS005G005082P05LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G005082P05LogY) = N3.frac (74336071481) (475419742407) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-74336071481) (475419742407))
  have hInt18 : (475419742407 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (32444031429656693187353951208416361467168386280870689377061406061775425632877798680870898400099786103680473798952378695 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15424533064931997015575247273438952939125394793345415895319044964510501183465547998968846915798108732507569048133652585636814818865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-74336071481 : Int) * (32712376997093142577228846935906383186774335945102147173356470287651979388279022256470076941767772341507459980609341524 : Int) * (15424533064931997015575247273438952939125394793345415895319044964510501183465547998968846915798108732507569048133652585636814818865 : Int) = (-2431709594769335975835808128722744726096233610631420904125208673996750171458248052029749554280818999280433288413322885464405477044 : Int) * 475419742407 * 32444031429656693187353951208416361467168386280870689377061406061775425632877798680870898400099786103680473798952378695 := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082P05LogY * q11EdgeS005G005082P05LogH0) = N3.frac (-2431709594769335975835808128722744726096233610631420904125208673996750171458248052029749554280818999280433288413322885464405477044) (15424533064931997015575247273438952939125394793345415895319044964510501183465547998968846915798108732507569048133652585636814818865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (15424533064931997015575247273438952939125394793345415895319044964510501183465547998968846915798108732507569048133652585636814818865 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15424533064931997015575247273438952939125394793345415895319044964510501183465547998968846915798108732507569048133652585636814818865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-2431709594769335975835808128722744726096233610631420904125208673996750171458248052029749554280818999280433288413322885464405477044 : Int) * (15424533064931997015575247273438952939125394793345415895319044964510501183465547998968846915798108732507569048133652585636814818865 : Int) = (-4863419189538671951671616257445489452192467221262841808250417347993500342916496104059499108561637998560866576826645770928810954088 : Int) * 1 * 15424533064931997015575247273438952939125394793345415895319044964510501183465547998968846915798108732507569048133652585636814818865 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G005082P05LogY * q11EdgeS005G005082P05LogH0)) = N3.frac (-4863419189538671951671616257445489452192467221262841808250417347993500342916496104059499108561637998560866576826645770928810954088) (15424533064931997015575247273438952939125394793345415895319044964510501183465547998968846915798108732507569048133652585636814818865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (475419742407 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (133329591572331349565761396830248656351978013536808302231397520620160598717993808676888427315028241316845922618935769024936072895286521165601 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (63387520080548288319004954587861322508615251520596962059790012560855222733479510956987137608390069126785123001202698130313557335519292577009180809341607 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (74336071481 : Int) * (28470511439821868273435057734603173588506083922202924492672657172447014312668874266447321152600002980526741421130152343885947664161 : Int) * (63387520080548288319004954587861322508615251520596962059790012560855222733479510956987137608390069126785123001202698130313557335519292577009180809341607 : Int) = (2116385973491226629881034505170823439044639534444261438074560304305228599631583521354429505120637130561248901313134528439525498874497077892441 : Int) * 475419742407 * 133329591572331349565761396830248656351978013536808302231397520620160598717993808676888427315028241316845922618935769024936072895286521165601 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G005082P05LogY) * q11EdgeS005G005082P05LogP6) = N3.frac (2116385973491226629881034505170823439044639534444261438074560304305228599631583521354429505120637130561248901313134528439525498874497077892441) (63387520080548288319004954587861322508615251520596962059790012560855222733479510956987137608390069126785123001202698130313557335519292577009180809341607) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (475419742407 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (475419742407 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (226023931470338234153649 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-74336071481 : Int) * (-74336071481 : Int) * (226023931470338234153649 : Int) = (5525851523228341533361 : Int) * 475419742407 * 475419742407 := by decide +kernel
  have hBridge37 : (q11EdgeS005G005082P05LogY * q11EdgeS005G005082P05LogY) = N3.frac (5525851523228341533361) (226023931470338234153649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G005082P05LogY ^ 2) = (q11EdgeS005G005082P05LogY * q11EdgeS005G005082P05LogY) := pow_two q11EdgeS005G005082P05LogY
  have hBridge39 : (q11EdgeS005G005082P05LogY ^ 2) = N3.frac (5525851523228341533361) (226023931470338234153649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (226023931470338234153649 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (226023931470338234153649 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 226023931470338234153649 - (5525851523228341533361 : Int) * 1) * (226023931470338234153649 : Int) = (220498079947109892620288 : Int) * 1 * 226023931470338234153649 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G005082P05LogY ^ 2)) = N3.frac (220498079947109892620288) (226023931470338234153649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (63387520080548288319004954587861322508615251520596962059790012560855222733479510956987137608390069126785123001202698130313557335519292577009180809341607 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (226023931470338234153649 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (61837816816331190225707282732538366812104611992078230295652119266809709146140441238893487907131568696754759985989214731206584562094490721703969144438784 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (220498079947109892620288 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (2116385973491226629881034505170823439044639534444261438074560304305228599631583521354429505120637130561248901313134528439525498874497077892441 : Int) * 226023931470338234153649 * (61837816816331190225707282732538366812104611992078230295652119266809709146140441238893487907131568696754759985989214731206584562094490721703969144438784 : Int) = (2116385973491226629881034505170823439044639534444261438074560304305228599631583521354429505120637130561248901313134528439525498874497077892441 : Int) * 63387520080548288319004954587861322508615251520596962059790012560855222733479510956987137608390069126785123001202698130313557335519292577009180809341607 * (220498079947109892620288 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G005082P05LogY) * q11EdgeS005G005082P05LogP6) / ((1 : Rat) - (q11EdgeS005G005082P05LogY ^ 2))) = N3.frac (2116385973491226629881034505170823439044639534444261438074560304305228599631583521354429505120637130561248901313134528439525498874497077892441) (61837816816331190225707282732538366812104611992078230295652119266809709146140441238893487907131568696754759985989214731206584562094490721703969144438784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (61837816816331190225707282732538366812104611992078230295652119266809709146140441238893487907131568696754759985989214731206584562094490721703969144438784 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (30918908408165595112853641366269183406052305996039115147826059633404854573070220619446743953565784348377379992994607365603292281047245360851984572219392 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (2116385973491226629881034505170823439044639534444261438074560304305228599631583521354429505120637130561248901313134528439525498874497077892441 : Int) * (30918908408165595112853641366269183406052305996039115147826059633404854573070220619446743953565784348377379992994607365603292281047245360851984572219392 : Int) = (2116385973491226629881034505170823439044639534444261438074560304305228599631583521354429505120637130561248901313134528439525498874497077892441 : Int) * 1 * 61837816816331190225707282732538366812104611992078230295652119266809709146140441238893487907131568696754759985989214731206584562094490721703969144438784 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G005082P05LogY) * q11EdgeS005G005082P05LogP6) / ((1 : Rat) - (q11EdgeS005G005082P05LogY ^ 2)))) = N3.frac (2116385973491226629881034505170823439044639534444261438074560304305228599631583521354429505120637130561248901313134528439525498874497077892441) (30918908408165595112853641366269183406052305996039115147826059633404854573070220619446743953565784348377379992994607365603292281047245360851984572219392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G005082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G005082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G005082P05LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G005082P05LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((802167341853 : Int) * 274877906944 - (200541835463 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge71 : (q11EdgeS005G005082P05LogUp - q11EdgeS005G005082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (802167341852 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (200541835463 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 274877906944 * (802167341852 : Int) = (1 : Int) * 1099511627776 * (200541835463 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G005082P05LogUp - q11EdgeS005G005082P05LogDown) / q11EdgeS005G005082P05LogDown) = N3.frac (1) (802167341852) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (15424533064931997015575247273438952939125394793345415895319044964510501183465547998968846915798108732507569048133652585636814818865 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (30918908408165595112853641366269183406052305996039115147826059633404854573070220619446743953565784348377379992994607365603292281047245360851984572219392 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (1700539962449107731206950275144805087332876829782151333130433279837267001518862134069570917446118139160755899614703405108181075457598494846859151472066560 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-4863419189538671951671616257445489452192467221262841808250417347993500342916496104059499108561637998560866576826645770928810954088 : Int) * 30918908408165595112853641366269183406052305996039115147826059633404854573070220619446743953565784348377379992994607365603292281047245360851984572219392 - (2116385973491226629881034505170823439044639534444261438074560304305228599631583521354429505120637130561248901313134528439525498874497077892441 : Int) * 15424533064931997015575247273438952939125394793345415895319044964510501183465547998968846915798108732507569048133652585636814818865) * (1700539962449107731206950275144805087332876829782151333130433279837267001518862134069570917446118139160755899614703405108181075457598494846859151472066560 : Int) = (-536187296752004472505113418545255553802558577452664738027161725368433033270794598374687886665120687509056876169439248751869322646099168100393803076752927 : Int) * 15424533064931997015575247273438952939125394793345415895319044964510501183465547998968846915798108732507569048133652585636814818865 * 30918908408165595112853641366269183406052305996039115147826059633404854573070220619446743953565784348377379992994607365603292281047245360851984572219392 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G005082P05LogY * q11EdgeS005G005082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS005G005082P05LogY) * q11EdgeS005G005082P05LogP6) / ((1 : Rat) - (q11EdgeS005G005082P05LogY ^ 2))))) = N3.frac (-536187296752004472505113418545255553802558577452664738027161725368433033270794598374687886665120687509056876169439248751869322646099168100393803076752927) (1700539962449107731206950275144805087332876829782151333130433279837267001518862134069570917446118139160755899614703405108181075457598494846859151472066560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G005082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1700539962449107731206950275144805087332876829782151333130433279837267001518862134069570917446118139160755899614703405108181075457598494846859151472066560 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (162176128621016286011405017389755734189307864168372281373065307601668071891676152617413608307468236843181219064207401762788875146636819348035731456000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-536187296752004472505113418545255553802558577452664738027161725368433033270794598374687886665120687509056876169439248751869322646099168100393803076752927 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1700539962449107731206950275144805087332876829782151333130433279837267001518862134069570917446118139160755899614703405108181075457598494846859151472066560) * (162176128621016286011405017389755734189307864168372281373065307601668071891676152617413608307468236843181219064207401762788875146636819348035731456000000000000000000000 : Int) = (61277120938216192278549323152335436135174740553373040828185600630050559409791281245950716514207813965879423825718043322432258033054961092960354202659691375536459061777 : Int) * 1700539962449107731206950275144805087332876829782151333130433279837267001518862134069570917446118139160755899614703405108181075457598494846859151472066560 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G005082P05LogY * q11EdgeS005G005082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS005G005082P05LogY) * q11EdgeS005G005082P05LogP6) / ((1 : Rat) - (q11EdgeS005G005082P05LogY ^ 2))))) + ((q11EdgeS005G005082P05LogK : Rat) * L2.lo)) = N3.frac (61277120938216192278549323152335436135174740553373040828185600630050559409791281245950716514207813965879423825718043322432258033054961092960354202659691375536459061777) (162176128621016286011405017389755734189307864168372281373065307601668071891676152617413608307468236843181219064207401762788875146636819348035731456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (15424533064931997015575247273438952939125394793345415895319044964510501183465547998968846915798108732507569048133652585636814818865 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (30918908408165595112853641366269183406052305996039115147826059633404854573070220619446743953565784348377379992994607365603292281047245360851984572219392 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (566846654149702577068983425048268362444292276594050444376811093279089000506287378023190305815372713053585299871567801702727025152532831615619717157355520 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-4863419189538671951671616257445489452192467221262841808250417347993500342916496104059499108561637998560866576826645770928810954088 : Int) * 30918908408165595112853641366269183406052305996039115147826059633404854573070220619446743953565784348377379992994607365603292281047245360851984572219392 + (2116385973491226629881034505170823439044639534444261438074560304305228599631583521354429505120637130561248901313134528439525498874497077892441 : Int) * 15424533064931997015575247273438952939125394793345415895319044964510501183465547998968846915798108732507569048133652585636814818865) * (566846654149702577068983425048268362444292276594050444376811093279089000506287378023190305815372713053585299871567801702727025152532831615619717157355520 : Int) = (-178729098839734005140359496419447252744589333052584796412764322393410466599073150805071233105377813981928930602567289869141508172583787741399708169528139 : Int) * 15424533064931997015575247273438952939125394793345415895319044964510501183465547998968846915798108732507569048133652585636814818865 * 30918908408165595112853641366269183406052305996039115147826059633404854573070220619446743953565784348377379992994607365603292281047245360851984572219392 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G005082P05LogY * q11EdgeS005G005082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082P05LogY) * q11EdgeS005G005082P05LogP6) / ((1 : Rat) - (q11EdgeS005G005082P05LogY ^ 2))))) = N3.frac (-178729098839734005140359496419447252744589333052584796412764322393410466599073150805071233105377813981928930602567289869141508172583787741399708169528139) (566846654149702577068983425048268362444292276594050444376811093279089000506287378023190305815372713053585299871567801702727025152532831615619717157355520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (566846654149702577068983425048268362444292276594050444376811093279089000506287378023190305815372713053585299871567801702727025152532831615619717157355520 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (802167341852 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (566846654149702577068983425048268362444292276594050444376811093279089000506287378023190305815372713053585299871567801702727025152532831615619717157355520 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-178729098839734005140359496419447252744589333052584796412764322393410466599073150805071233105377813981928930602567289869141508172583787741399708169528139 : Int) * 802167341852 + (1 : Int) * 566846654149702577068983425048268362444292276594050444376811093279089000506287378023190305815372713053585299871567801702727025152532831615619717157355520) * (566846654149702577068983425048268362444292276594050444376811093279089000506287378023190305815372713053585299871567801702727025152532831615619717157355520 : Int) = (-178729098839027361246279991655224689654812976014440512151638911836590052117915539250601325642996059963516308279956388310376752037198870845606285888578379 : Int) * 566846654149702577068983425048268362444292276594050444376811093279089000506287378023190305815372713053585299871567801702727025152532831615619717157355520 * 802167341852 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G005082P05LogY * q11EdgeS005G005082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082P05LogY) * q11EdgeS005G005082P05LogP6) / ((1 : Rat) - (q11EdgeS005G005082P05LogY ^ 2))))) + ((q11EdgeS005G005082P05LogUp - q11EdgeS005G005082P05LogDown) / q11EdgeS005G005082P05LogDown)) = N3.frac (-178729098839027361246279991655224689654812976014440512151638911836590052117915539250601325642996059963516308279956388310376752037198870845606285888578379) (566846654149702577068983425048268362444292276594050444376811093279089000506287378023190305815372713053585299871567801702727025152532831615619717157355520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G005082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (566846654149702577068983425048268362444292276594050444376811093279089000506287378023190305815372713053585299871567801702727025152532831615619717157355520 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (54058709540338762003801672463251911396435954722790760457688435867222690630558717539137869435822745614393739688069133920929625048878939782678577152000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-178729098839027361246279991655224689654812976014440512151638911836590052117915539250601325642996059963516308279956388310376752037198870845606285888578379 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 566846654149702577068983425048268362444292276594050444376811093279089000506287378023190305815372713053585299871567801702727025152532831615619717157355520) * (54058709540338762003801672463251911396435954722790760457688435867222690630558717539137869435822745614393739688069133920929625048878939782678577152000000000000000000000 : Int) = (20425706986873379043410470780686169159510818709990975165498520862293369995339439364759488485135113306790585499502100369406607832171238193473914151845177775471752170661 : Int) * 566846654149702577068983425048268362444292276594050444376811093279089000506287378023190305815372713053585299871567801702727025152532831615619717157355520 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G005082P05LogY * q11EdgeS005G005082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082P05LogY) * q11EdgeS005G005082P05LogP6) / ((1 : Rat) - (q11EdgeS005G005082P05LogY ^ 2))))) + ((q11EdgeS005G005082P05LogUp - q11EdgeS005G005082P05LogDown) / q11EdgeS005G005082P05LogDown)) + ((q11EdgeS005G005082P05LogK : Rat) * L2.hi)) = N3.frac (20425706986873379043410470780686169159510818709990975165498520862293369995339439364759488485135113306790585499502100369406607832171238193473914151845177775471752170661) (54058709540338762003801672463251911396435954722790760457688435867222690630558717539137869435822745614393739688069133920929625048878939782678577152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (162176128621016286011405017389755734189307864168372281373065307601668071891676152617413608307468236843181219064207401762788875146636819348035731456000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (415442812460 : Int) * 162176128621016286011405017389755734189307864168372281373065307601668071891676152617413608307468236843181219064207401762788875146636819348035731456000000000000000000000 ≤ (61277120938216192278549323152335436135174740553373040828185600630050559409791281245950716514207813965879423825718043322432258033054961092960354202659691375536459061777 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (61277120938216192278549323152335436135174740553373040828185600630050559409791281245950716514207813965879423825718043322432258033054961092960354202659691375536459061777 : Int) * 1099511627776 < ((415442812460 : Int)+1) * 162176128621016286011405017389755734189307864168372281373065307601668071891676152617413608307468236843181219064207401762788875146636819348035731456000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G005082P05LogY * q11EdgeS005G005082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS005G005082P05LogY) * q11EdgeS005G005082P05LogP6) / ((1 : Rat) - (q11EdgeS005G005082P05LogY ^ 2))))) + ((q11EdgeS005G005082P05LogK : Rat) * L2.lo))) = N3.frac (415442812460) 1099511627776 := root129_rdn_cert (415442812460 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (54058709540338762003801672463251911396435954722790760457688435867222690630558717539137869435822745614393739688069133920929625048878939782678577152000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((415442812612 : Int)-1) * 54058709540338762003801672463251911396435954722790760457688435867222690630558717539137869435822745614393739688069133920929625048878939782678577152000000000000000000000 < (20425706986873379043410470780686169159510818709990975165498520862293369995339439364759488485135113306790585499502100369406607832171238193473914151845177775471752170661 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (20425706986873379043410470780686169159510818709990975165498520862293369995339439364759488485135113306790585499502100369406607832171238193473914151845177775471752170661 : Int) * 1099511627776 ≤ (415442812612 : Int) * 54058709540338762003801672463251911396435954722790760457688435867222690630558717539137869435822745614393739688069133920929625048878939782678577152000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G005082P05LogY * q11EdgeS005G005082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082P05LogY) * q11EdgeS005G005082P05LogP6) / ((1 : Rat) - (q11EdgeS005G005082P05LogY ^ 2))))) + ((q11EdgeS005G005082P05LogUp - q11EdgeS005G005082P05LogDown) / q11EdgeS005G005082P05LogDown)) + ((q11EdgeS005G005082P05LogK : Rat) * L2.hi))) = N3.frac (415442812612) 1099511627776 := root129_rup_cert (415442812612 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G005082P05LogPositive.lo = N3.frac (103860703115) (274877906944) := by simp only [q11EdgeS005G005082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G005082P05LogPositive.hi = N3.frac (103860703153) (274877906944) := by simp only [q11EdgeS005G005082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (415442812460 : Int) * 274877906944 = (103860703115 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G005082P05LogY * q11EdgeS005G005082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS005G005082P05LogY) * q11EdgeS005G005082P05LogP6) / ((1 : Rat) - (q11EdgeS005G005082P05LogY ^ 2))))) + ((q11EdgeS005G005082P05LogK : Rat) * L2.lo))) = q11EdgeS005G005082P05LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (415442812612 : Int) * 274877906944 = (103860703153 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G005082P05LogY * q11EdgeS005G005082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082P05LogY) * q11EdgeS005G005082P05LogP6) / ((1 : Rat) - (q11EdgeS005G005082P05LogY ^ 2))))) + ((q11EdgeS005G005082P05LogUp - q11EdgeS005G005082P05LogDown) / q11EdgeS005G005082P05LogDown)) + ((q11EdgeS005G005082P05LogK : Rat) * L2.hi))) = q11EdgeS005G005082P05LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G005082P05LogValue : QI := ⟨((103860703115 : Rat) / 274877906944), ((103860703153 : Rat) / 274877906944)⟩
theorem q11EdgeS005G005082P05LogValue_exact : logI q11EdgeS005G005082P05LogArgument = q11EdgeS005G005082P05LogValue := by
  refine q11LogI082_exact q11EdgeS005G005082P05LogArgument q11EdgeS005G005082P05LogK q11EdgeS005G005082P05LogPositive q11EdgeS005G005082P05LogValue q11EdgeS005G005082P05LogK_exact q11EdgeS005G005082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P05LogArgument = N3.frac (46328854250478274077418914917532223335769) (31750927326649399359278026465732506250000) := by simp only [q11EdgeS005G005082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (31750927326649399359278026465732506250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 31750927326649399359278026465732506250000 < (46328854250478274077418914917532223335769 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G005082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082P05LogPositive.lo = N3.frac (103860703115) (274877906944) := by simp only [q11EdgeS005G005082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G005082P05LogPositive.hi = N3.frac (103860703153) (274877906944) := by simp only [q11EdgeS005G005082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G005082P05LogValue.lo = N3.frac (103860703115) (274877906944) := by simp only [q11EdgeS005G005082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G005082P05LogValue.hi = N3.frac (103860703153) (274877906944) := by simp only [q11EdgeS005G005082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (103860703115 : Int) * 274877906944 = (103860703115 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G005082P05LogPositive.lo = q11EdgeS005G005082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (103860703153 : Int) * 274877906944 = (103860703153 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G005082P05LogPositive.hi = q11EdgeS005G005082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G005082P05AtanMagnitude : Rat := ((72981766012471960613 : Rat) / 202490780235000000000)
def q11EdgeS005G005082P05AtanReduced : Rat := ((72981766012471960613 : Rat) / 202490780235000000000)
def q11EdgeS005G005082P05AtanRatio : Rat := ((89436283814887842452 : Rat) / 882944886952471960613)
def q11EdgeS005G005082P05AtanDown : Rat := ((55686507421 : Rat) / 549755813888)
def q11EdgeS005G005082P05AtanUp : Rat := ((111373014843 : Rat) / 1099511627776)
def q11EdgeS005G005082P05AtanIndex : Nat := 1
theorem q11EdgeS005G005082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G005082P05AtanArgument = q11EdgeS005G005082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS005G005082P05AtanArgument = N3.frac (72981766012471960613) (202490780235000000000) := by simp only [q11EdgeS005G005082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (202490780235000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 202490780235000000000 ≤ (72981766012471960613 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G005082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G005082P05AtanMagnitude = N3.frac (72981766012471960613) (202490780235000000000) := by simp only [q11EdgeS005G005082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (202490780235000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (202490780235000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (72981766012471960613 : Int) * 202490780235000000000 = (72981766012471960613 : Int) * 202490780235000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G005082P05AtanArgument = q11EdgeS005G005082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G005082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS005G005082P05AtanMagnitude = q11EdgeS005G005082P05AtanReduced := by
  have hBridge1 : q11EdgeS005G005082P05AtanMagnitude = N3.frac (72981766012471960613) (202490780235000000000) := by simp only [q11EdgeS005G005082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (202490780235000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (72981766012471960613 : Int) * 1 ≤ (1 : Int) * 202490780235000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G005082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G005082P05AtanReduced = N3.frac (72981766012471960613) (202490780235000000000) := by simp only [q11EdgeS005G005082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (202490780235000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (202490780235000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (72981766012471960613 : Int) * 202490780235000000000 = (72981766012471960613 : Int) * 202490780235000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G005082P05AtanMagnitude = q11EdgeS005G005082P05AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G005082P05AtanIndex_exact : atIdx q11EdgeS005G005082P05AtanReduced = q11EdgeS005G005082P05AtanIndex := by
  have hBridge1 : q11EdgeS005G005082P05AtanReduced = N3.frac (72981766012471960613) (202490780235000000000) := by simp only [q11EdgeS005G005082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 202490780235000000000 ≤ (72981766012471960613 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G005082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (202490780235000000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (72981766012471960613 : Int) * 8 < (3 : Int) * 202490780235000000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G005082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G005082P05AtanIndex]
theorem q11EdgeS005G005082P05AtanRatio_exact : (q11EdgeS005G005082P05AtanReduced - (q11EdgeS005G005082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS005G005082P05AtanReduced * ((q11EdgeS005G005082P05AtanIndex : Rat) / 4)) = q11EdgeS005G005082P05AtanRatio := by
  have hBridge1 : q11EdgeS005G005082P05AtanReduced = N3.frac (72981766012471960613) (202490780235000000000) := by simp only [q11EdgeS005G005082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G005082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G005082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G005082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G005082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (202490780235000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (202490780235000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((72981766012471960613 : Int) * 4 - (1 : Int) * 202490780235000000000) * (202490780235000000000 : Int) = (22359070953721960613 : Int) * 202490780235000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G005082P05AtanReduced - ((q11EdgeS005G005082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (22359070953721960613) (202490780235000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (202490780235000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (809963120940000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (72981766012471960613 : Int) * (1 : Int) * (809963120940000000000 : Int) = (72981766012471960613 : Int) * 202490780235000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082P05AtanReduced * ((q11EdgeS005G005082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (72981766012471960613) (809963120940000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (809963120940000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (809963120940000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 809963120940000000000 + (72981766012471960613 : Int) * 1) * (809963120940000000000 : Int) = (882944886952471960613 : Int) * 1 * 809963120940000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G005082P05AtanReduced * ((q11EdgeS005G005082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (882944886952471960613) (809963120940000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (202490780235000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (809963120940000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (882944886952471960613 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (882944886952471960613 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (22359070953721960613 : Int) * 809963120940000000000 * (882944886952471960613 : Int) = (89436283814887842452 : Int) * 202490780235000000000 * (882944886952471960613 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G005082P05AtanReduced - ((q11EdgeS005G005082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G005082P05AtanReduced * ((q11EdgeS005G005082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (89436283814887842452) (882944886952471960613) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G005082P05AtanRatio = N3.frac (89436283814887842452) (882944886952471960613) := by simp only [q11EdgeS005G005082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (882944886952471960613 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (882944886952471960613 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (89436283814887842452 : Int) * 882944886952471960613 = (89436283814887842452 : Int) * 882944886952471960613 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G005082P05AtanReduced - ((q11EdgeS005G005082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G005082P05AtanReduced * ((q11EdgeS005G005082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G005082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G005082P05AtanDown_exact : rdn q11EdgeS005G005082P05AtanRatio = q11EdgeS005G005082P05AtanDown := by
  have hBridge1 : q11EdgeS005G005082P05AtanRatio = N3.frac (89436283814887842452) (882944886952471960613) := by simp only [q11EdgeS005G005082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (882944886952471960613 : Nat) := by decide +kernel
  have hInt3 : (111373014842 : Int) * 882944886952471960613 ≤ (89436283814887842452 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (89436283814887842452 : Int) * 1099511627776 < ((111373014842 : Int)+1) * 882944886952471960613 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G005082P05AtanRatio) = N3.frac (111373014842) 1099511627776 := root129_rdn_cert (111373014842 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G005082P05AtanDown = N3.frac (55686507421) (549755813888) := by simp only [q11EdgeS005G005082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (111373014842 : Int) * 549755813888 = (55686507421 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G005082P05AtanRatio) = q11EdgeS005G005082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G005082P05AtanUp_exact : rup q11EdgeS005G005082P05AtanRatio = q11EdgeS005G005082P05AtanUp := by
  have hBridge1 : q11EdgeS005G005082P05AtanRatio = N3.frac (89436283814887842452) (882944886952471960613) := by simp only [q11EdgeS005G005082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (882944886952471960613 : Nat) := by decide +kernel
  have hInt3 : ((111373014843 : Int)-1) * 882944886952471960613 < (89436283814887842452 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (89436283814887842452 : Int) * 1099511627776 ≤ (111373014843 : Int) * 882944886952471960613 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G005082P05AtanRatio) = N3.frac (111373014843) 1099511627776 := root129_rup_cert (111373014843 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G005082P05AtanUp = N3.frac (111373014843) (1099511627776) := by simp only [q11EdgeS005G005082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (111373014843 : Int) * 1099511627776 = (111373014843 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G005082P05AtanRatio) = q11EdgeS005G005082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G005082P05AtanH0 : Rat := ((8708087400367662062393593195385335415481792424067099916019037586979301102775988247676552192726318548224915429331922721357 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G005082P05AtanH1 : Rat := ((9578077142268088522703921423363831796863995345705751795490546012881480020972027498360073687929883 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G005082P05AtanH2 : Rat := ((18992538629727811487447797427727598225914746651038590182759461685163593917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G005082P05AtanH3 : Rat := ((8971481576506391729878106136525247901192467579759 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G005082P05AtanH4 : Rat := ((3296637119961488437800815 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G005082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G005082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G005082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G005082P05AtanP1 : Rat := ((3100987108749088071241 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G005082P05AtanP2 : Rat := ((9616121048628028567910986060531561491280081 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G005082P05AtanP3 : Rat := ((29819467407966279245684422554464767744226809870904733516412250521 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G005082P05AtanP4 : Rat := ((92469784021867015765662680776336625079344429980254614349608342312353623628999987366561 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G005082P05AtanP5 : Rat := ((286747608200622018140764924771836102218236045454811721298272779137097890817137401647253374785618546349172201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G005082P05AtanP6 : Rat := ((889200636494763168595428063121596104801439347265102905260241027701594320546436111315169340448518742797870560522844274164064771441 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G005082P05AtanH6_exact : hsum (-q11EdgeS005G005082P05AtanDown ^ 2) 6 0 = q11EdgeS005G005082P05AtanH6 := by
  have hBridge1 : q11EdgeS005G005082P05AtanDown = N3.frac (55686507421) (549755813888) := by simp only [q11EdgeS005G005082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55686507421 : Int) * (55686507421 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3100987108749088071241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G005082P05AtanDown * q11EdgeS005G005082P05AtanDown) = N3.frac (3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P05AtanDown ^ 2) = (q11EdgeS005G005082P05AtanDown * q11EdgeS005G005082P05AtanDown) := pow_two q11EdgeS005G005082P05AtanDown
  have hBridge8 : (q11EdgeS005G005082P05AtanDown ^ 2) = N3.frac (3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P05AtanDown ^ 2)) = N3.frac (-3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G005082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G005082P05AtanH5_exact : hsum (-q11EdgeS005G005082P05AtanDown ^ 2) 5 1 = q11EdgeS005G005082P05AtanH5 := by
  have hBridge1 : q11EdgeS005G005082P05AtanDown = N3.frac (55686507421) (549755813888) := by simp only [q11EdgeS005G005082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55686507421 : Int) * (55686507421 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3100987108749088071241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G005082P05AtanDown * q11EdgeS005G005082P05AtanDown) = N3.frac (3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P05AtanDown ^ 2) = (q11EdgeS005G005082P05AtanDown * q11EdgeS005G005082P05AtanDown) := pow_two q11EdgeS005G005082P05AtanDown
  have hBridge8 : (q11EdgeS005G005082P05AtanDown ^ 2) = N3.frac (3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P05AtanDown ^ 2)) = N3.frac (-3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3100987108749088071241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P05AtanDown ^ 2)) * q11EdgeS005G005082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G005082P05AtanDown ^ 2)) * q11EdgeS005G005082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G005082P05AtanDown ^ 2)) * q11EdgeS005G005082P05AtanH6)) = q11EdgeS005G005082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P05AtanDown ^ 2) 5 0 q11EdgeS005G005082P05AtanH6 q11EdgeS005G005082P05AtanH5 q11EdgeS005G005082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4884d836f81aa2d1 : q11EdgeS005G005082P05AtanH4 = N3.frac (3296637119961488437800815) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G005082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P05AtanH4_exact : hsum (-q11EdgeS005G005082P05AtanDown ^ 2) 4 2 = q11EdgeS005G005082P05AtanH4 := by
  have hBridge1 : q11EdgeS005G005082P05AtanDown = N3.frac (55686507421) (549755813888) := by simp only [q11EdgeS005G005082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55686507421 : Int) * (55686507421 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3100987108749088071241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G005082P05AtanDown * q11EdgeS005G005082P05AtanDown) = N3.frac (3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P05AtanDown ^ 2) = (q11EdgeS005G005082P05AtanDown * q11EdgeS005G005082P05AtanDown) := pow_two q11EdgeS005G005082P05AtanDown
  have hBridge8 : (q11EdgeS005G005082P05AtanDown ^ 2) = N3.frac (3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P05AtanDown ^ 2)) = N3.frac (-3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P05AtanH4 = N3.frac (3296637119961488437800815) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4884d836f81aa2d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3100987108749088071241 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3100987108749088071241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P05AtanDown ^ 2)) * q11EdgeS005G005082P05AtanH5) = N3.frac (-3100987108749088071241) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3100987108749088071241 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3296637119961488437800815 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G005082P05AtanDown ^ 2)) * q11EdgeS005G005082P05AtanH5)) = N3.frac (3296637119961488437800815) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3296637119961488437800815 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3296637119961488437800815 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G005082P05AtanDown ^ 2)) * q11EdgeS005G005082P05AtanH5)) = q11EdgeS005G005082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P05AtanDown ^ 2) 4 1 q11EdgeS005G005082P05AtanH5 q11EdgeS005G005082P05AtanH4 q11EdgeS005G005082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2dd9596347aab4fb : q11EdgeS005G005082P05AtanH3 = N3.frac (8971481576506391729878106136525247901192467579759) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G005082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P05AtanH3_exact : hsum (-q11EdgeS005G005082P05AtanDown ^ 2) 3 3 = q11EdgeS005G005082P05AtanH3 := by
  have hBridge1 : q11EdgeS005G005082P05AtanDown = N3.frac (55686507421) (549755813888) := by simp only [q11EdgeS005G005082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55686507421 : Int) * (55686507421 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3100987108749088071241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G005082P05AtanDown * q11EdgeS005G005082P05AtanDown) = N3.frac (3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P05AtanDown ^ 2) = (q11EdgeS005G005082P05AtanDown * q11EdgeS005G005082P05AtanDown) := pow_two q11EdgeS005G005082P05AtanDown
  have hBridge8 : (q11EdgeS005G005082P05AtanDown ^ 2) = N3.frac (3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P05AtanDown ^ 2)) = N3.frac (-3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P05AtanH3 = N3.frac (8971481576506391729878106136525247901192467579759) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2dd9596347aab4fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P05AtanH4 = N3.frac (3296637119961488437800815) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4884d836f81aa2d1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3100987108749088071241 : Int) * (3296637119961488437800815 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-10222829211224296643884823700964754704087861415 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P05AtanDown ^ 2)) * q11EdgeS005G005082P05AtanH4) = N3.frac (-10222829211224296643884823700964754704087861415) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-10222829211224296643884823700964754704087861415 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8971481576506391729878106136525247901192467579759 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G005082P05AtanDown ^ 2)) * q11EdgeS005G005082P05AtanH4)) = N3.frac (8971481576506391729878106136525247901192467579759) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8971481576506391729878106136525247901192467579759 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8971481576506391729878106136525247901192467579759 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G005082P05AtanDown ^ 2)) * q11EdgeS005G005082P05AtanH4)) = q11EdgeS005G005082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P05AtanDown ^ 2) 3 2 q11EdgeS005G005082P05AtanH4 q11EdgeS005G005082P05AtanH3 q11EdgeS005G005082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_80551d9f391d4e92 : q11EdgeS005G005082P05AtanH2 = N3.frac (18992538629727811487447797427727598225914746651038590182759461685163593917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G005082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P05AtanH2_exact : hsum (-q11EdgeS005G005082P05AtanDown ^ 2) 2 4 = q11EdgeS005G005082P05AtanH2 := by
  have hBridge1 : q11EdgeS005G005082P05AtanDown = N3.frac (55686507421) (549755813888) := by simp only [q11EdgeS005G005082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55686507421 : Int) * (55686507421 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3100987108749088071241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G005082P05AtanDown * q11EdgeS005G005082P05AtanDown) = N3.frac (3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P05AtanDown ^ 2) = (q11EdgeS005G005082P05AtanDown * q11EdgeS005G005082P05AtanDown) := pow_two q11EdgeS005G005082P05AtanDown
  have hBridge8 : (q11EdgeS005G005082P05AtanDown ^ 2) = N3.frac (3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P05AtanDown ^ 2)) = N3.frac (-3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P05AtanH2 = N3.frac (18992538629727811487447797427727598225914746651038590182759461685163593917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_80551d9f391d4e92
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P05AtanH3 = N3.frac (8971481576506391729878106136525247901192467579759) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2dd9596347aab4fb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3100987108749088071241 : Int) * (8971481576506391729878106136525247901192467579759 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-27820448715126266264269164500863265655945483963544269630211092641610919 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P05AtanDown ^ 2)) * q11EdgeS005G005082P05AtanH3) = N3.frac (-27820448715126266264269164500863265655945483963544269630211092641610919) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-27820448715126266264269164500863265655945483963544269630211092641610919 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18992538629727811487447797427727598225914746651038590182759461685163593917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G005082P05AtanDown ^ 2)) * q11EdgeS005G005082P05AtanH3)) = N3.frac (18992538629727811487447797427727598225914746651038590182759461685163593917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18992538629727811487447797427727598225914746651038590182759461685163593917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18992538629727811487447797427727598225914746651038590182759461685163593917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G005082P05AtanDown ^ 2)) * q11EdgeS005G005082P05AtanH3)) = q11EdgeS005G005082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P05AtanDown ^ 2) 2 3 q11EdgeS005G005082P05AtanH3 q11EdgeS005G005082P05AtanH2 q11EdgeS005G005082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_88544b2cddedd6a8 : q11EdgeS005G005082P05AtanH1 = N3.frac (9578077142268088522703921423363831796863995345705751795490546012881480020972027498360073687929883) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G005082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P05AtanH1_exact : hsum (-q11EdgeS005G005082P05AtanDown ^ 2) 1 5 = q11EdgeS005G005082P05AtanH1 := by
  have hBridge1 : q11EdgeS005G005082P05AtanDown = N3.frac (55686507421) (549755813888) := by simp only [q11EdgeS005G005082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55686507421 : Int) * (55686507421 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3100987108749088071241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G005082P05AtanDown * q11EdgeS005G005082P05AtanDown) = N3.frac (3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P05AtanDown ^ 2) = (q11EdgeS005G005082P05AtanDown * q11EdgeS005G005082P05AtanDown) := pow_two q11EdgeS005G005082P05AtanDown
  have hBridge8 : (q11EdgeS005G005082P05AtanDown ^ 2) = N3.frac (3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P05AtanDown ^ 2)) = N3.frac (-3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P05AtanH1 = N3.frac (9578077142268088522703921423363831796863995345705751795490546012881480020972027498360073687929883) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_88544b2cddedd6a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P05AtanH2 = N3.frac (18992538629727811487447797427727598225914746651038590182759461685163593917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_80551d9f391d4e92
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3100987108749088071241 : Int) * (18992538629727811487447797427727598225914746651038590182759461685163593917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-58895617453205013101742915018327157691175448520552693918958116160175382452346858188837290240997 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P05AtanDown ^ 2)) * q11EdgeS005G005082P05AtanH2) = N3.frac (-58895617453205013101742915018327157691175448520552693918958116160175382452346858188837290240997) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-58895617453205013101742915018327157691175448520552693918958116160175382452346858188837290240997 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9578077142268088522703921423363831796863995345705751795490546012881480020972027498360073687929883 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G005082P05AtanDown ^ 2)) * q11EdgeS005G005082P05AtanH2)) = N3.frac (9578077142268088522703921423363831796863995345705751795490546012881480020972027498360073687929883) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9578077142268088522703921423363831796863995345705751795490546012881480020972027498360073687929883 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9578077142268088522703921423363831796863995345705751795490546012881480020972027498360073687929883 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G005082P05AtanDown ^ 2)) * q11EdgeS005G005082P05AtanH2)) = q11EdgeS005G005082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P05AtanDown ^ 2) 1 4 q11EdgeS005G005082P05AtanH2 q11EdgeS005G005082P05AtanH1 q11EdgeS005G005082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_dfe9678e9d0ad77c : q11EdgeS005G005082P05AtanH0 = N3.frac (8708087400367662062393593195385335415481792424067099916019037586979301102775988247676552192726318548224915429331922721357) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G005082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P05AtanH0_exact : hsum (-q11EdgeS005G005082P05AtanDown ^ 2) 0 6 = q11EdgeS005G005082P05AtanH0 := by
  have hBridge1 : q11EdgeS005G005082P05AtanDown = N3.frac (55686507421) (549755813888) := by simp only [q11EdgeS005G005082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55686507421 : Int) * (55686507421 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3100987108749088071241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G005082P05AtanDown * q11EdgeS005G005082P05AtanDown) = N3.frac (3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P05AtanDown ^ 2) = (q11EdgeS005G005082P05AtanDown * q11EdgeS005G005082P05AtanDown) := pow_two q11EdgeS005G005082P05AtanDown
  have hBridge8 : (q11EdgeS005G005082P05AtanDown ^ 2) = N3.frac (3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P05AtanDown ^ 2)) = N3.frac (-3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P05AtanH0 = N3.frac (8708087400367662062393593195385335415481792424067099916019037586979301102775988247676552192726318548224915429331922721357) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_dfe9678e9d0ad77c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P05AtanH1 = N3.frac (9578077142268088522703921423363831796863995345705751795490546012881480020972027498360073687929883) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_88544b2cddedd6a8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3100987108749088071241 : Int) * (9578077142268088522703921423363831796863995345705751795490546012881480020972027498360073687929883 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-29701493744777647721406737222512381932690556551317537065175958346230157271233177510675491956960344280362393798516794803 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P05AtanDown ^ 2)) * q11EdgeS005G005082P05AtanH1) = N3.frac (-29701493744777647721406737222512381932690556551317537065175958346230157271233177510675491956960344280362393798516794803) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-29701493744777647721406737222512381932690556551317537065175958346230157271233177510675491956960344280362393798516794803 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8708087400367662062393593195385335415481792424067099916019037586979301102775988247676552192726318548224915429331922721357 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G005082P05AtanDown ^ 2)) * q11EdgeS005G005082P05AtanH1)) = N3.frac (8708087400367662062393593195385335415481792424067099916019037586979301102775988247676552192726318548224915429331922721357) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8708087400367662062393593195385335415481792424067099916019037586979301102775988247676552192726318548224915429331922721357 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8708087400367662062393593195385335415481792424067099916019037586979301102775988247676552192726318548224915429331922721357 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G005082P05AtanDown ^ 2)) * q11EdgeS005G005082P05AtanH1)) = q11EdgeS005G005082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P05AtanDown ^ 2) 0 5 q11EdgeS005G005082P05AtanH1 q11EdgeS005G005082P05AtanH0 q11EdgeS005G005082P05AtanH1_exact hBridge33
theorem q11EdgeS005G005082P05AtanP0_exact : (q11EdgeS005G005082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G005082P05AtanP0 := by
  have hBridge1 : q11EdgeS005G005082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G005082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f29e784d9a485d21 : q11EdgeS005G005082P05AtanP1 = N3.frac (3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G005082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P05AtanP1_exact : (q11EdgeS005G005082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G005082P05AtanP1 := by
  have hBridge1 : q11EdgeS005G005082P05AtanP1 = N3.frac (3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f29e784d9a485d21
  have hBridge2 : q11EdgeS005G005082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P05AtanDown = N3.frac (55686507421) (549755813888) := by simp only [q11EdgeS005G005082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55686507421 : Int) * (55686507421 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3100987108749088071241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G005082P05AtanDown * q11EdgeS005G005082P05AtanDown) = N3.frac (3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P05AtanDown ^ 2) = (q11EdgeS005G005082P05AtanDown * q11EdgeS005G005082P05AtanDown) := pow_two q11EdgeS005G005082P05AtanDown
  have hBridge10 : (q11EdgeS005G005082P05AtanDown ^ 2) = N3.frac (3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3100987108749088071241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3100987108749088071241 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P05AtanP0 * (q11EdgeS005G005082P05AtanDown ^ 2)) = N3.frac (3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3100987108749088071241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3100987108749088071241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P05AtanP0 * (q11EdgeS005G005082P05AtanDown ^ 2)) = q11EdgeS005G005082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P05AtanDown ^ 2) 0 q11EdgeS005G005082P05AtanP0 q11EdgeS005G005082P05AtanP1 q11EdgeS005G005082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1ed96fc55286ac81 : q11EdgeS005G005082P05AtanP2 = N3.frac (9616121048628028567910986060531561491280081) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G005082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P05AtanP2_exact : (q11EdgeS005G005082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G005082P05AtanP2 := by
  have hBridge1 : q11EdgeS005G005082P05AtanP2 = N3.frac (9616121048628028567910986060531561491280081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1ed96fc55286ac81
  have hBridge2 : q11EdgeS005G005082P05AtanP1 = N3.frac (3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f29e784d9a485d21
  have hBridge3 : q11EdgeS005G005082P05AtanDown = N3.frac (55686507421) (549755813888) := by simp only [q11EdgeS005G005082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55686507421 : Int) * (55686507421 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3100987108749088071241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G005082P05AtanDown * q11EdgeS005G005082P05AtanDown) = N3.frac (3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P05AtanDown ^ 2) = (q11EdgeS005G005082P05AtanDown * q11EdgeS005G005082P05AtanDown) := pow_two q11EdgeS005G005082P05AtanDown
  have hBridge10 : (q11EdgeS005G005082P05AtanDown ^ 2) = N3.frac (3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3100987108749088071241 : Int) * (3100987108749088071241 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (9616121048628028567910986060531561491280081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P05AtanP1 * (q11EdgeS005G005082P05AtanDown ^ 2)) = N3.frac (9616121048628028567910986060531561491280081) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9616121048628028567910986060531561491280081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (9616121048628028567910986060531561491280081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P05AtanP1 * (q11EdgeS005G005082P05AtanDown ^ 2)) = q11EdgeS005G005082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P05AtanDown ^ 2) 1 q11EdgeS005G005082P05AtanP1 q11EdgeS005G005082P05AtanP2 q11EdgeS005G005082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_06de69b1ba696e6b : q11EdgeS005G005082P05AtanP3 = N3.frac (29819467407966279245684422554464767744226809870904733516412250521) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G005082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P05AtanP3_exact : (q11EdgeS005G005082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G005082P05AtanP3 := by
  have hBridge1 : q11EdgeS005G005082P05AtanP3 = N3.frac (29819467407966279245684422554464767744226809870904733516412250521) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_06de69b1ba696e6b
  have hBridge2 : q11EdgeS005G005082P05AtanP2 = N3.frac (9616121048628028567910986060531561491280081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1ed96fc55286ac81
  have hBridge3 : q11EdgeS005G005082P05AtanDown = N3.frac (55686507421) (549755813888) := by simp only [q11EdgeS005G005082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55686507421 : Int) * (55686507421 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3100987108749088071241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G005082P05AtanDown * q11EdgeS005G005082P05AtanDown) = N3.frac (3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P05AtanDown ^ 2) = (q11EdgeS005G005082P05AtanDown * q11EdgeS005G005082P05AtanDown) := pow_two q11EdgeS005G005082P05AtanDown
  have hBridge10 : (q11EdgeS005G005082P05AtanDown ^ 2) = N3.frac (3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9616121048628028567910986060531561491280081 : Int) * (3100987108749088071241 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (29819467407966279245684422554464767744226809870904733516412250521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P05AtanP2 * (q11EdgeS005G005082P05AtanDown ^ 2)) = N3.frac (29819467407966279245684422554464767744226809870904733516412250521) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29819467407966279245684422554464767744226809870904733516412250521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (29819467407966279245684422554464767744226809870904733516412250521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P05AtanP2 * (q11EdgeS005G005082P05AtanDown ^ 2)) = q11EdgeS005G005082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P05AtanDown ^ 2) 2 q11EdgeS005G005082P05AtanP2 q11EdgeS005G005082P05AtanP3 q11EdgeS005G005082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ec3cde5287d6fa86 : q11EdgeS005G005082P05AtanP4 = N3.frac (92469784021867015765662680776336625079344429980254614349608342312353623628999987366561) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G005082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P05AtanP4_exact : (q11EdgeS005G005082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G005082P05AtanP4 := by
  have hBridge1 : q11EdgeS005G005082P05AtanP4 = N3.frac (92469784021867015765662680776336625079344429980254614349608342312353623628999987366561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ec3cde5287d6fa86
  have hBridge2 : q11EdgeS005G005082P05AtanP3 = N3.frac (29819467407966279245684422554464767744226809870904733516412250521) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_06de69b1ba696e6b
  have hBridge3 : q11EdgeS005G005082P05AtanDown = N3.frac (55686507421) (549755813888) := by simp only [q11EdgeS005G005082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55686507421 : Int) * (55686507421 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3100987108749088071241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G005082P05AtanDown * q11EdgeS005G005082P05AtanDown) = N3.frac (3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P05AtanDown ^ 2) = (q11EdgeS005G005082P05AtanDown * q11EdgeS005G005082P05AtanDown) := pow_two q11EdgeS005G005082P05AtanDown
  have hBridge10 : (q11EdgeS005G005082P05AtanDown ^ 2) = N3.frac (3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29819467407966279245684422554464767744226809870904733516412250521 : Int) * (3100987108749088071241 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (92469784021867015765662680776336625079344429980254614349608342312353623628999987366561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P05AtanP3 * (q11EdgeS005G005082P05AtanDown ^ 2)) = N3.frac (92469784021867015765662680776336625079344429980254614349608342312353623628999987366561) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92469784021867015765662680776336625079344429980254614349608342312353623628999987366561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (92469784021867015765662680776336625079344429980254614349608342312353623628999987366561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P05AtanP3 * (q11EdgeS005G005082P05AtanDown ^ 2)) = q11EdgeS005G005082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P05AtanDown ^ 2) 3 q11EdgeS005G005082P05AtanP3 q11EdgeS005G005082P05AtanP4 q11EdgeS005G005082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9d03c993e4b2cce8 : q11EdgeS005G005082P05AtanP5 = N3.frac (286747608200622018140764924771836102218236045454811721298272779137097890817137401647253374785618546349172201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G005082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P05AtanP5_exact : (q11EdgeS005G005082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G005082P05AtanP5 := by
  have hBridge1 : q11EdgeS005G005082P05AtanP5 = N3.frac (286747608200622018140764924771836102218236045454811721298272779137097890817137401647253374785618546349172201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9d03c993e4b2cce8
  have hBridge2 : q11EdgeS005G005082P05AtanP4 = N3.frac (92469784021867015765662680776336625079344429980254614349608342312353623628999987366561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ec3cde5287d6fa86
  have hBridge3 : q11EdgeS005G005082P05AtanDown = N3.frac (55686507421) (549755813888) := by simp only [q11EdgeS005G005082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55686507421 : Int) * (55686507421 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3100987108749088071241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G005082P05AtanDown * q11EdgeS005G005082P05AtanDown) = N3.frac (3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P05AtanDown ^ 2) = (q11EdgeS005G005082P05AtanDown * q11EdgeS005G005082P05AtanDown) := pow_two q11EdgeS005G005082P05AtanDown
  have hBridge10 : (q11EdgeS005G005082P05AtanDown ^ 2) = N3.frac (3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (92469784021867015765662680776336625079344429980254614349608342312353623628999987366561 : Int) * (3100987108749088071241 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (286747608200622018140764924771836102218236045454811721298272779137097890817137401647253374785618546349172201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P05AtanP4 * (q11EdgeS005G005082P05AtanDown ^ 2)) = N3.frac (286747608200622018140764924771836102218236045454811721298272779137097890817137401647253374785618546349172201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (286747608200622018140764924771836102218236045454811721298272779137097890817137401647253374785618546349172201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (286747608200622018140764924771836102218236045454811721298272779137097890817137401647253374785618546349172201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P05AtanP4 * (q11EdgeS005G005082P05AtanDown ^ 2)) = q11EdgeS005G005082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P05AtanDown ^ 2) 4 q11EdgeS005G005082P05AtanP4 q11EdgeS005G005082P05AtanP5 q11EdgeS005G005082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2adbbad0846f1aaf : q11EdgeS005G005082P05AtanP6 = N3.frac (889200636494763168595428063121596104801439347265102905260241027701594320546436111315169340448518742797870560522844274164064771441) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G005082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P05AtanP6_exact : (q11EdgeS005G005082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G005082P05AtanP6 := by
  have hBridge1 : q11EdgeS005G005082P05AtanP6 = N3.frac (889200636494763168595428063121596104801439347265102905260241027701594320546436111315169340448518742797870560522844274164064771441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2adbbad0846f1aaf
  have hBridge2 : q11EdgeS005G005082P05AtanP5 = N3.frac (286747608200622018140764924771836102218236045454811721298272779137097890817137401647253374785618546349172201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9d03c993e4b2cce8
  have hBridge3 : q11EdgeS005G005082P05AtanDown = N3.frac (55686507421) (549755813888) := by simp only [q11EdgeS005G005082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55686507421 : Int) * (55686507421 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3100987108749088071241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G005082P05AtanDown * q11EdgeS005G005082P05AtanDown) = N3.frac (3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P05AtanDown ^ 2) = (q11EdgeS005G005082P05AtanDown * q11EdgeS005G005082P05AtanDown) := pow_two q11EdgeS005G005082P05AtanDown
  have hBridge10 : (q11EdgeS005G005082P05AtanDown ^ 2) = N3.frac (3100987108749088071241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (286747608200622018140764924771836102218236045454811721298272779137097890817137401647253374785618546349172201 : Int) * (3100987108749088071241 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (889200636494763168595428063121596104801439347265102905260241027701594320546436111315169340448518742797870560522844274164064771441 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P05AtanP5 * (q11EdgeS005G005082P05AtanDown ^ 2)) = N3.frac (889200636494763168595428063121596104801439347265102905260241027701594320546436111315169340448518742797870560522844274164064771441) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (889200636494763168595428063121596104801439347265102905260241027701594320546436111315169340448518742797870560522844274164064771441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (889200636494763168595428063121596104801439347265102905260241027701594320546436111315169340448518742797870560522844274164064771441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P05AtanP5 * (q11EdgeS005G005082P05AtanDown ^ 2)) = q11EdgeS005G005082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P05AtanDown ^ 2) 5 q11EdgeS005G005082P05AtanP5 q11EdgeS005G005082P05AtanP6 q11EdgeS005G005082P05AtanP5_exact hBridge19
def q11EdgeS005G005082P05AtanSeries : QI := ⟨((1905266685925282191070955588781524332861002834023057540055882189931549764208736890061698250152553884855915346056014426006603606899063264233571468244589731019 : Rat) / (45045 * 2 ^ 507)), ((1905266685942790765488113087827149655640535747313494103637785408577039604293850106162108169825645727257834022836062755676352997243468290854588119752916083509 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G005082P05AtanShifted : QI := ⟨((622643682225540367059559253326078856390381920716752955027402870619877267350324009450893775147032294450530161660387518289328554850067712982901706837061525601513308259939547 : Rat) / (4295825958251953125 * 2 ^ 507)), ((622643682227210114837012167402730605112117628051576368853169669662796079393164545585369277968860018442405448097909103751518990560989541074624277302772199965384150142880549 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G005082P05AtanPositive : QI := ⟨((622643682225540367059559253326078856390381920716752955027402870619877267350324009450893775147032294450530161660387518289328554850067712982901706837061525601513308259939547 : Rat) / (4295825958251953125 * 2 ^ 507)), ((622643682227210114837012167402730605112117628051576368853169669662796079393164545585369277968860018442405448097909103751518990560989541074624277302772199965384150142880549 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G005082P05AtanValue : QI := ⟨((95087831083 : Rat) / 274877906944), ((190175662167 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_c4b9ab905f0140ec : q11EdgeS005G005082P05AtanSeries.lo = N3.frac (1905266685925282191070955588781524332861002834023057540055882189931549764208736890061698250152553884855915346056014426006603606899063264233571468244589731019) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G005082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6e173ec6baece292 : q11EdgeS005G005082P05AtanSeries.hi = N3.frac (1905266685942790765488113087827149655640535747313494103637785408577039604293850106162108169825645727257834022836062755676352997243468290854588119752916083509) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G005082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P05AtanSeries_exact : atser q11EdgeS005G005082P05AtanRatio = q11EdgeS005G005082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G005082P05AtanRatio q11EdgeS005G005082P05AtanDown q11EdgeS005G005082P05AtanUp q11EdgeS005G005082P05AtanH0 q11EdgeS005G005082P05AtanP6 q11EdgeS005G005082P05AtanSeries
    q11EdgeS005G005082P05AtanDown_exact q11EdgeS005G005082P05AtanUp_exact q11EdgeS005G005082P05AtanH0_exact q11EdgeS005G005082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P05AtanDown = N3.frac (55686507421) (549755813888) := by simp only [q11EdgeS005G005082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G005082P05AtanUp = N3.frac (111373014843) (1099511627776) := by simp only [q11EdgeS005G005082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G005082P05AtanH0 = N3.frac (8708087400367662062393593195385335415481792424067099916019037586979301102775988247676552192726318548224915429331922721357) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_dfe9678e9d0ad77c
  have hBridge7 : q11EdgeS005G005082P05AtanP6 = N3.frac (889200636494763168595428063121596104801439347265102905260241027701594320546436111315169340448518742797870560522844274164064771441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2adbbad0846f1aaf
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (55686507421 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G005082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (55686507421 : Int) * (8708087400367662062393593195385335415481792424067099916019037586979301102775988247676552192726318548224915429331922721357 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (484922973643290411565900992497680583568800952113194138475342613364600783833128553254849109687947960057736699432589515695045095690297 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G005082P05AtanDown * q11EdgeS005G005082P05AtanH0) = N3.frac (484922973643290411565900992497680583568800952113194138475342613364600783833128553254849109687947960057736699432589515695045095690297) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (55686507421 : Int) * (889200636494763168595428063121596104801439347265102905260241027701594320546436111315169340448518742797870560522844274164064771441 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (49516477842923552615626778983692417915390045942959548988103071925353498704640567287854559546758114439271209271552797313264551466373915363661 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G005082P05AtanDown * q11EdgeS005G005082P05AtanP6) = N3.frac (49516477842923552615626778983692417915390045942959548988103071925353498704640567287854559546758114439271209271552797313264551466373915363661) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (49516477842923552615626778983692417915390045942959548988103071925353498704640567287854559546758114439271209271552797313264551466373915363661 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (49516477842923552615626778983692417915390045942959548988103071925353498704640567287854559546758114439271209271552797313264551466373915363661 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G005082P05AtanDown * q11EdgeS005G005082P05AtanP6) / (13 : Rat)) = N3.frac (49516477842923552615626778983692417915390045942959548988103071925353498704640567287854559546758114439271209271552797313264551466373915363661) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((484922973643290411565900992497680583568800952113194138475342613364600783833128553254849109687947960057736699432589515695045095690297 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (49516477842923552615626778983692417915390045942959548988103071925353498704640567287854559546758114439271209271552797313264551466373915363661 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1905266685925282191070955588781524332861002834023057540055882189931549764208736890061698250152553884855915346056014426006603606899063264233571468244589731019 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G005082P05AtanDown * q11EdgeS005G005082P05AtanH0) - ((q11EdgeS005G005082P05AtanDown * q11EdgeS005G005082P05AtanP6) / (13 : Rat))) = N3.frac (1905266685925282191070955588781524332861002834023057540055882189931549764208736890061698250152553884855915346056014426006603606899063264233571468244589731019) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((484922973643290411565900992497680583568800952113194138475342613364600783833128553254849109687947960057736699432589515695045095690297 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (49516477842923552615626778983692417915390045942959548988103071925353498704640567287854559546758114439271209271552797313264551466373915363661 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1905266685925625340262407049001150626439359822479211193074266899606037318497179589807721409283858716953574379789078575486855467784444187575233439478059901749 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G005082P05AtanDown * q11EdgeS005G005082P05AtanH0) + ((q11EdgeS005G005082P05AtanDown * q11EdgeS005G005082P05AtanP6) / (13 : Rat))) = N3.frac (1905266685925625340262407049001150626439359822479211193074266899606037318497179589807721409283858716953574379789078575486855467784444187575233439478059901749) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((111373014843 : Int) * 549755813888 - (55686507421 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G005082P05AtanUp - q11EdgeS005G005082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1905266685925625340262407049001150626439359822479211193074266899606037318497179589807721409283858716953574379789078575486855467784444187575233439478059901749 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1905266685942790765488113087827149655640535747313494103637785408577039604293850106162108169825645727257834022836062755676352997243468290854588119752916083509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G005082P05AtanDown * q11EdgeS005G005082P05AtanH0) + ((q11EdgeS005G005082P05AtanDown * q11EdgeS005G005082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G005082P05AtanUp - q11EdgeS005G005082P05AtanDown)) = N3.frac (1905266685942790765488113087827149655640535747313494103637785408577039604293850106162108169825645727257834022836062755676352997243468290854588119752916083509) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G005082P05AtanSeries.lo = N3.frac (1905266685925282191070955588781524332861002834023057540055882189931549764208736890061698250152553884855915346056014426006603606899063264233571468244589731019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c4b9ab905f0140ec
  have hBridge52 : q11EdgeS005G005082P05AtanSeries.hi = N3.frac (1905266685942790765488113087827149655640535747313494103637785408577039604293850106162108169825645727257834022836062755676352997243468290854588119752916083509) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6e173ec6baece292
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1905266685925282191070955588781524332861002834023057540055882189931549764208736890061698250152553884855915346056014426006603606899063264233571468244589731019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1905266685925282191070955588781524332861002834023057540055882189931549764208736890061698250152553884855915346056014426006603606899063264233571468244589731019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G005082P05AtanDown * q11EdgeS005G005082P05AtanH0) - ((q11EdgeS005G005082P05AtanDown * q11EdgeS005G005082P05AtanP6) / (13 : Rat))) = q11EdgeS005G005082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1905266685942790765488113087827149655640535747313494103637785408577039604293850106162108169825645727257834022836062755676352997243468290854588119752916083509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1905266685942790765488113087827149655640535747313494103637785408577039604293850106162108169825645727257834022836062755676352997243468290854588119752916083509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G005082P05AtanDown * q11EdgeS005G005082P05AtanH0) + ((q11EdgeS005G005082P05AtanDown * q11EdgeS005G005082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G005082P05AtanUp - q11EdgeS005G005082P05AtanDown)) = q11EdgeS005G005082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ae74b46b3253556b : q11EdgeS005G005082P05AtanShifted.lo = N3.frac (622643682225540367059559253326078856390381920716752955027402870619877267350324009450893775147032294450530161660387518289328554850067712982901706837061525601513308259939547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G005082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3fece2ffa364a62b : q11EdgeS005G005082P05AtanShifted.hi = N3.frac (622643682227210114837012167402730605112117628051576368853169669662796079393164545585369277968860018442405448097909103751518990560989541074624277302772199965384150142880549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G005082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P05AtanShifted_exact : atanS q11EdgeS005G005082P05AtanReduced = q11EdgeS005G005082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G005082P05AtanReduced q11EdgeS005G005082P05AtanRatio q11EdgeS005G005082P05AtanIndex q11EdgeS005G005082P05AtanSeries q11EdgeS005G005082P05AtanShifted
    q11EdgeS005G005082P05AtanIndex_exact q11EdgeS005G005082P05AtanRatio_exact q11EdgeS005G005082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G005082P05AtanSeries.lo = N3.frac (1905266685925282191070955588781524332861002834023057540055882189931549764208736890061698250152553884855915346056014426006603606899063264233571468244589731019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c4b9ab905f0140ec
  have hBridge9 : q11EdgeS005G005082P05AtanSeries.hi = N3.frac (1905266685942790765488113087827149655640535747313494103637785408577039604293850106162108169825645727257834022836062755676352997243468290854588119752916083509) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6e173ec6baece292
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1905266685925282191070955588781524332861002834023057540055882189931549764208736890061698250152553884855915346056014426006603606899063264233571468244589731019 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (622643682225540367059559253326078856390381920716752955027402870619877267350324009450893775147032294450530161660387518289328554850067712982901706837061525601513308259939547 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G005082P05AtanSeries.lo) = N3.frac (622643682225540367059559253326078856390381920716752955027402870619877267350324009450893775147032294450530161660387518289328554850067712982901706837061525601513308259939547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1905266685942790765488113087827149655640535747313494103637785408577039604293850106162108169825645727257834022836062755676352997243468290854588119752916083509 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (622643682227210114837012167402730605112117628051576368853169669662796079393164545585369277968860018442405448097909103751518990560989541074624277302772199965384150142880549 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G005082P05AtanSeries.hi) = N3.frac (622643682227210114837012167402730605112117628051576368853169669662796079393164545585369277968860018442405448097909103751518990560989541074624277302772199965384150142880549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G005082P05AtanShifted.lo = N3.frac (622643682225540367059559253326078856390381920716752955027402870619877267350324009450893775147032294450530161660387518289328554850067712982901706837061525601513308259939547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ae74b46b3253556b
  have hBridge21 : q11EdgeS005G005082P05AtanShifted.hi = N3.frac (622643682227210114837012167402730605112117628051576368853169669662796079393164545585369277968860018442405448097909103751518990560989541074624277302772199965384150142880549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3fece2ffa364a62b
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (622643682225540367059559253326078856390381920716752955027402870619877267350324009450893775147032294450530161660387518289328554850067712982901706837061525601513308259939547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (622643682225540367059559253326078856390381920716752955027402870619877267350324009450893775147032294450530161660387518289328554850067712982901706837061525601513308259939547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G005082P05AtanSeries.lo) = q11EdgeS005G005082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (622643682227210114837012167402730605112117628051576368853169669662796079393164545585369277968860018442405448097909103751518990560989541074624277302772199965384150142880549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (622643682227210114837012167402730605112117628051576368853169669662796079393164545585369277968860018442405448097909103751518990560989541074624277302772199965384150142880549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G005082P05AtanSeries.hi) = q11EdgeS005G005082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G005082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_73a74cffb7abc304 : q11EdgeS005G005082P05AtanPositive.lo = N3.frac (622643682225540367059559253326078856390381920716752955027402870619877267350324009450893775147032294450530161660387518289328554850067712982901706837061525601513308259939547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G005082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_898d874028e4b8d6 : q11EdgeS005G005082P05AtanPositive.hi = N3.frac (622643682227210114837012167402730605112117628051576368853169669662796079393164545585369277968860018442405448097909103751518990560989541074624277302772199965384150142880549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G005082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P05AtanPositive_exact : atanP q11EdgeS005G005082P05AtanMagnitude = q11EdgeS005G005082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G005082P05AtanMagnitude q11EdgeS005G005082P05AtanReduced q11EdgeS005G005082P05AtanShifted q11EdgeS005G005082P05AtanPositive
    q11EdgeS005G005082P05AtanReduced_exact q11EdgeS005G005082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P05AtanMagnitude = N3.frac (72981766012471960613) (202490780235000000000) := by simp only [q11EdgeS005G005082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (202490780235000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (72981766012471960613 : Int) * 1 ≤ (1 : Int) * 202490780235000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G005082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082P05AtanShifted.lo = N3.frac (622643682225540367059559253326078856390381920716752955027402870619877267350324009450893775147032294450530161660387518289328554850067712982901706837061525601513308259939547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ae74b46b3253556b
  have hBridge10 : q11EdgeS005G005082P05AtanShifted.hi = N3.frac (622643682227210114837012167402730605112117628051576368853169669662796079393164545585369277968860018442405448097909103751518990560989541074624277302772199965384150142880549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3fece2ffa364a62b
  have hBridge11 : q11EdgeS005G005082P05AtanPositive.lo = N3.frac (622643682225540367059559253326078856390381920716752955027402870619877267350324009450893775147032294450530161660387518289328554850067712982901706837061525601513308259939547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_73a74cffb7abc304
  have hBridge12 : q11EdgeS005G005082P05AtanPositive.hi = N3.frac (622643682227210114837012167402730605112117628051576368853169669662796079393164545585369277968860018442405448097909103751518990560989541074624277302772199965384150142880549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_898d874028e4b8d6
  have hInt13 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (622643682225540367059559253326078856390381920716752955027402870619877267350324009450893775147032294450530161660387518289328554850067712982901706837061525601513308259939547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (622643682225540367059559253326078856390381920716752955027402870619877267350324009450893775147032294450530161660387518289328554850067712982901706837061525601513308259939547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G005082P05AtanShifted.lo = q11EdgeS005G005082P05AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (622643682227210114837012167402730605112117628051576368853169669662796079393164545585369277968860018442405448097909103751518990560989541074624277302772199965384150142880549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (622643682227210114837012167402730605112117628051576368853169669662796079393164545585369277968860018442405448097909103751518990560989541074624277302772199965384150142880549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G005082P05AtanShifted.hi = q11EdgeS005G005082P05AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G005082P05AtanValue_exact : atanI q11EdgeS005G005082P05AtanArgument = q11EdgeS005G005082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G005082P05AtanArgument q11EdgeS005G005082P05AtanMagnitude q11EdgeS005G005082P05AtanPositive q11EdgeS005G005082P05AtanValue
    q11EdgeS005G005082P05AtanMagnitude_exact q11EdgeS005G005082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P05AtanArgument = N3.frac (72981766012471960613) (202490780235000000000) := by simp only [q11EdgeS005G005082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (202490780235000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 202490780235000000000 ≤ (72981766012471960613 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G005082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082P05AtanPositive.lo = N3.frac (622643682225540367059559253326078856390381920716752955027402870619877267350324009450893775147032294450530161660387518289328554850067712982901706837061525601513308259939547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_73a74cffb7abc304
  have hBridge10 : q11EdgeS005G005082P05AtanPositive.hi = N3.frac (622643682227210114837012167402730605112117628051576368853169669662796079393164545585369277968860018442405448097909103751518990560989541074624277302772199965384150142880549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_898d874028e4b8d6
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (380351324332 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (622643682225540367059559253326078856390381920716752955027402870619877267350324009450893775147032294450530161660387518289328554850067712982901706837061525601513308259939547 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1475376012318764333044761021604792692650506766872523463018380865523099950776604854652487142532711889326149614489680131480535716709522025310708393188963093812997453326057472 rfl
  have hInt13 : (622643682225540367059559253326078856390381920716752955027402870619877267350324009450893775147032294450530161660387518289328554850067712982901706837061525601513308259939547 : Int) * 1099511627776 < ((380351324332 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 324549279828229203756314782760431963252796955832674943259388417629858384905140327533998469147224057437298758148576013522030095315739297078051171328412906187002546673942527 rfl
  have hBridge14 : (rdn q11EdgeS005G005082P05AtanPositive.lo) = N3.frac (380351324332) 1099511627776 := root129_rdn_cert (380351324332 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((380351324334 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (622643682227210114837012167402730605112117628051576368853169669662796079393164545585369277968860018442405448097909103751518990560989541074624277302772199965384150142880549 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1511357816934382543857713490152122880521637429253441923797353497805931347108566612089883640604820732268315796520727257492308891303787987474354791149889776748975408518529023 rfl
  have hInt17 : (622643682227210114837012167402730605112117628051576368853169669662796079393164545585369277968860018442405448097909103751518990560989541074624277302772199965384150142880549 : Int) * 1099511627776 ≤ (380351324334 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 288567475212610992943362314213101775381666293451756482480415785347026988573178570096601971075115214495132576117528887510256920721473334914404773367486223251024591481470976 rfl
  have hBridge18 : (rup q11EdgeS005G005082P05AtanPositive.hi) = N3.frac (380351324334) 1099511627776 := root129_rup_cert (380351324334 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G005082P05AtanValue.lo = N3.frac (95087831083) (274877906944) := by simp only [q11EdgeS005G005082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G005082P05AtanValue.hi = N3.frac (190175662167) (549755813888) := by simp only [q11EdgeS005G005082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (380351324332 : Int) * 274877906944 = (95087831083 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G005082P05AtanPositive.lo) = q11EdgeS005G005082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (380351324334 : Int) * 549755813888 = (190175662167 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G005082P05AtanPositive.hi) = q11EdgeS005G005082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G005082P05 : EV := ⟨⟨((66969817915 : Rat) / 1099511627776), ((66969817949 : Rat) / 1099511627776)⟩, ⟨((103860703115 : Rat) / 549755813888), ((103860703153 : Rat) / 549755813888)⟩, ⟨((95087831083 : Rat) / 274877906944), ((190175662167 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G005082P05AtU_exact : edge q11EdgeS005G005082P05U q11EdgeS005G005082Y = q11EdgeS005G005082P05 := by
  refine q11Edge082_exact q11EdgeS005G005082P05U q11EdgeS005G005082Y q11EdgeS005G005082P05LogArgument q11EdgeS005G005082P05AtanArgument q11EdgeS005G005082P05LogValue q11EdgeS005G005082P05AtanValue q11EdgeS005G005082P05
    q11EdgeS005G005082P05LogArgument_exact q11EdgeS005G005082P05AtanArgument_exact q11EdgeS005G005082P05LogValue_exact q11EdgeS005G005082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P05U = N3.frac (72981766012471960613) (178187898934381622500) := by simp only [q11EdgeS005G005082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 178187898934381622500 ≤ (72981766012471960613 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G005082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (71275159573752649 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 71275159573752649 ≤ (80996312094000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G005082P05LogValue.lo = N3.frac (103860703115) (274877906944) := by simp only [q11EdgeS005G005082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G005082P05LogValue.hi = N3.frac (103860703153) (274877906944) := by simp only [q11EdgeS005G005082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (103860703115 : Int) * (549755813888 : Int) = (103860703115 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P05LogValue.lo) = N3.frac (103860703115) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (103860703153 : Int) * (549755813888 : Int) = (103860703153 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P05LogValue.hi) = N3.frac (103860703153) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G005082P05AtanValue.lo = N3.frac (95087831083) (274877906944) := by simp only [q11EdgeS005G005082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G005082P05AtanValue.hi = N3.frac (190175662167) (549755813888) := by simp only [q11EdgeS005G005082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((103860703115 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-445895110773 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P05LogValue.lo) - (1 : Rat)) = N3.frac (-445895110773) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (178187898934381622500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (97959833403663656783477473280000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (72981766012471960613 : Int) * (-445895110773 : Int) * (97959833403663656783477473280000 : Int) = (-32542212640540351377090127983849 : Int) * 178187898934381622500 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P05LogValue.lo) - (1 : Rat))) = N3.frac (-32542212640540351377090127983849) (97959833403663656783477473280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (153062239693224463724183552 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (80996312094000000 : Int) * (95087831083 : Int) * (153062239693224463724183552 : Int) = (60170028458907984514078125 : Int) * 71275159573752649 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G005082Y * q11EdgeS005G005082P05AtanValue.lo) = N3.frac (60170028458907984514078125) (153062239693224463724183552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (97959833403663656783477473280000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (153062239693224463724183552 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (97959833403663656783477473280000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-32542212640540351377090127983849 : Int) * 153062239693224463724183552 + (60170028458907984514078125 : Int) * 97959833403663656783477473280000) * (97959833403663656783477473280000 : Int) = (5966605573160758711919872016151 : Int) * 97959833403663656783477473280000 * 153062239693224463724183552 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P05AtanValue.lo)) = N3.frac (5966605573160758711919872016151) (97959833403663656783477473280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((103860703153 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-445895110735 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P05LogValue.hi) - (1 : Rat)) = N3.frac (-445895110735) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (178187898934381622500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (19591966680732731356695494656000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (72981766012471960613 : Int) * (-445895110735 : Int) * (19591966680732731356695494656000 : Int) = (-6508442527553408853723238696111 : Int) * 178187898934381622500 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P05LogValue.hi) - (1 : Rat))) = N3.frac (-6508442527553408853723238696111) (19591966680732731356695494656000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (306124479386448927448367104 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (80996312094000000 : Int) * (190175662167 : Int) * (306124479386448927448367104 : Int) = (120340056918448752716390625 : Int) * 71275159573752649 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G005082Y * q11EdgeS005G005082P05AtanValue.hi) = N3.frac (120340056918448752716390625) (306124479386448927448367104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (19591966680732731356695494656000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (306124479386448927448367104 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (19591966680732731356695494656000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-6508442527553408853723238696111 : Int) * 306124479386448927448367104 + (120340056918448752716390625 : Int) * 19591966680732731356695494656000) * (19591966680732731356695494656000 : Int) = (1193321115227311320125761303889 : Int) * 19591966680732731356695494656000 * 306124479386448927448367104 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P05AtanValue.hi)) = N3.frac (1193321115227311320125761303889) (19591966680732731356695494656000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (97959833403663656783477473280000 : Nat) := by decide +kernel
  have hInt79 : (66969817915 : Int) * 97959833403663656783477473280000 ≤ (5966605573160758711919872016151 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (5966605573160758711919872016151 : Int) * 1099511627776 < ((66969817915 : Int)+1) * 97959833403663656783477473280000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P05AtanValue.lo))) = N3.frac (66969817915) 1099511627776 := root129_rdn_cert (66969817915 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (19591966680732731356695494656000 : Nat) := by decide +kernel
  have hInt83 : ((66969817949 : Int)-1) * 19591966680732731356695494656000 < (1193321115227311320125761303889 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1193321115227311320125761303889 : Int) * 1099511627776 ≤ (66969817949 : Int) * 19591966680732731356695494656000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P05AtanValue.hi))) = N3.frac (66969817949) 1099511627776 := root129_rup_cert (66969817949 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G005082P05.g.lo = N3.frac (66969817915) (1099511627776) := by simp only [q11EdgeS005G005082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (66969817915 : Int) * 1099511627776 = (66969817915 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P05AtanValue.lo))) = q11EdgeS005G005082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G005082P05.g.hi = N3.frac (66969817949) (1099511627776) := by simp only [q11EdgeS005G005082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (66969817949 : Int) * 1099511627776 = (66969817949 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P05AtanValue.hi))) = q11EdgeS005G005082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G005082P05.l.lo = N3.frac (103860703115) (549755813888) := by simp only [q11EdgeS005G005082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (103860703115 : Int) * 549755813888 = (103860703115 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P05LogValue.lo) = q11EdgeS005G005082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G005082P05.l.hi = N3.frac (103860703153) (549755813888) := by simp only [q11EdgeS005G005082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (103860703153 : Int) * 549755813888 = (103860703153 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P05LogValue.hi) = q11EdgeS005G005082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G005082P05.a.lo = N3.frac (95087831083) (274877906944) := by simp only [q11EdgeS005G005082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (95087831083 : Int) * 274877906944 = (95087831083 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G005082P05AtanValue.lo = q11EdgeS005G005082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G005082P05.a.hi = N3.frac (190175662167) (549755813888) := by simp only [q11EdgeS005G005082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (190175662167 : Int) * 549755813888 = (190175662167 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G005082P05AtanValue.hi = q11EdgeS005G005082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G005082P05_exact : edge (q11EdgeS005G005082X - pinnedEdge 5) q11EdgeS005G005082Y = q11EdgeS005G005082P05 := by
  rw [q11EdgeS005G005082P05U_exact]
  exact q11EdgeS005G005082P05AtU_exact

end Li2Lean.P0.Q11Data
end
