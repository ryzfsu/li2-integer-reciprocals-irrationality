/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G021.Coordinates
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

def q11EdgeS005G021082F04U : Rat := ((125832821487645759741661 : Rat) / 25989659636683470445000)
def q11EdgeS005G021082F04LogArgument : Rat := ((16384258334045383368564379205383764081459038921 : Rat) / 675462408030653980970098047889188498025000000)
def q11EdgeS005G021082F04AtanArgument : Rat := ((125832821487645759741661 : Rat) / 23459739352850000000000)
theorem q11EdgeS005G021082F04U_exact : q11EdgeS005G021082X + frequencyEdge 4 = q11EdgeS005G021082F04U := by
  have hBridge1 : q11EdgeS005G021082X = N3.frac (8879353122570142739161) (25989659636683470445000) := by simp only [q11EdgeS005G021082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((8879353122570142739161 : Int) * 2 + (9 : Int) * 25989659636683470445000) * (25989659636683470445000 : Int) = (125832821487645759741661 : Int) * 25989659636683470445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G021082X + frequencyEdge 4) = N3.frac (125832821487645759741661) (25989659636683470445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G021082F04U = N3.frac (125832821487645759741661) (25989659636683470445000) := by simp only [q11EdgeS005G021082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (125832821487645759741661 : Int) * 25989659636683470445000 = (125832821487645759741661 : Int) * 25989659636683470445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G021082X + frequencyEdge 4) = q11EdgeS005G021082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G021082F04LogArgument_exact : q11EdgeS005G021082F04U ^ 2 + q11EdgeS005G021082Y ^ 2 = q11EdgeS005G021082F04LogArgument := by
  have hBridge1 : q11EdgeS005G021082F04U = N3.frac (125832821487645759741661) (25989659636683470445000) := by simp only [q11EdgeS005G021082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (125832821487645759741661 : Int) * (125832821487645759741661 : Int) * (675462408030653980970098047889188498025000000 : Int) = (15833898963541724431761256705383764081459038921 : Int) * 25989659636683470445000 * 25989659636683470445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082F04U * q11EdgeS005G021082F04U) = N3.frac (15833898963541724431761256705383764081459038921) (675462408030653980970098047889188498025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F04U ^ 2) = (q11EdgeS005G021082F04U * q11EdgeS005G021082F04U) := pow_two q11EdgeS005G021082F04U
  have hBridge8 : (q11EdgeS005G021082F04U ^ 2) = N3.frac (15833898963541724431761256705383764081459038921) (675462408030653980970098047889188498025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082Y = N3.frac (4691947870570000000) (5197931927336694089) := by simp only [q11EdgeS005G021082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (27018496321226159238803921915567539921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4691947870570000000 : Int) * (4691947870570000000 : Int) * (27018496321226159238803921915567539921 : Int) = (22014374820146357472124900000000000000 : Int) * 5197931927336694089 * 5197931927336694089 := by decide +kernel
  have hBridge14 : (q11EdgeS005G021082Y * q11EdgeS005G021082Y) = N3.frac (22014374820146357472124900000000000000) (27018496321226159238803921915567539921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G021082Y ^ 2) = (q11EdgeS005G021082Y * q11EdgeS005G021082Y) := pow_two q11EdgeS005G021082Y
  have hBridge16 : (q11EdgeS005G021082Y ^ 2) = N3.frac (22014374820146357472124900000000000000) (27018496321226159238803921915567539921) := hBridge15.trans hBridge14
  have hInt17 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27018496321226159238803921915567539921 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((15833898963541724431761256705383764081459038921 : Int) * 27018496321226159238803921915567539921 + (22014374820146357472124900000000000000 : Int) * 675462408030653980970098047889188498025000000) * (675462408030653980970098047889188498025000000 : Int) = (16384258334045383368564379205383764081459038921 : Int) * 675462408030653980970098047889188498025000000 * 27018496321226159238803921915567539921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G021082F04U ^ 2) + (q11EdgeS005G021082Y ^ 2)) = N3.frac (16384258334045383368564379205383764081459038921) (675462408030653980970098047889188498025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G021082F04LogArgument = N3.frac (16384258334045383368564379205383764081459038921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16384258334045383368564379205383764081459038921 : Int) * 675462408030653980970098047889188498025000000 = (16384258334045383368564379205383764081459038921 : Int) * 675462408030653980970098047889188498025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G021082F04U ^ 2) + (q11EdgeS005G021082Y ^ 2)) = q11EdgeS005G021082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G021082F04AtanArgument_exact : q11EdgeS005G021082F04U / q11EdgeS005G021082Y = q11EdgeS005G021082F04AtanArgument := by
  have hBridge1 : q11EdgeS005G021082F04U = N3.frac (125832821487645759741661) (25989659636683470445000) := by simp only [q11EdgeS005G021082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082Y = N3.frac (4691947870570000000) (5197931927336694089) := by simp only [q11EdgeS005G021082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4691947870570000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (125832821487645759741661 : Int) * 5197931927336694089 * (23459739352850000000000 : Int) = (125832821487645759741661 : Int) * 25989659636683470445000 * (4691947870570000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082F04U / q11EdgeS005G021082Y) = N3.frac (125832821487645759741661) (23459739352850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G021082F04AtanArgument = N3.frac (125832821487645759741661) (23459739352850000000000) := by simp only [q11EdgeS005G021082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (125832821487645759741661 : Int) * 23459739352850000000000 = (125832821487645759741661 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G021082F04U / q11EdgeS005G021082Y) = q11EdgeS005G021082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G021082F04LogK : Int := 5
def q11EdgeS005G021082F04LogDown : Rat := ((833442132409 : Rat) / 1099511627776)
def q11EdgeS005G021082F04LogUp : Rat := ((416721066205 : Rat) / 549755813888)
def q11EdgeS005G021082F04LogY : Rat := ((-266069495367 : Rat) / 1932953760185)
theorem q11EdgeS005G021082F04LogK_exact : logRed q11EdgeS005G021082F04LogArgument = q11EdgeS005G021082F04LogK := by
  have hBridge1 : q11EdgeS005G021082F04LogArgument = N3.frac (16384258334045383368564379205383764081459038921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (675462408030653980970098047889188498025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (293463267371107827878992191165128064917199481 : Int) * 16384258334045383368564379205383764081459038921 + (-7118350224966266781537331972972597511056568524 : Int) * 675462408030653980970098047889188498025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G021082F04LogArgument.num = (16384258334045383368564379205383764081459038921 : Int) ∧ q11EdgeS005G021082F04LogArgument.den = (675462408030653980970098047889188498025000000 : Nat) := N3.canonical hInt2 (293463267371107827878992191165128064917199481) (-7118350224966266781537331972972597511056568524) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 153 ≤ 16384258334045383368564379205383764081459038921 := by decide +kernel
  have hInt6 : (16384258334045383368564379205383764081459038921 : Nat) < 2 ^ (153 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 16384258334045383368564379205383764081459038921 = 153 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 148 ≤ 675462408030653980970098047889188498025000000 := by decide +kernel
  have hInt9 : (675462408030653980970098047889188498025000000 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 675462408030653980970098047889188498025000000 = 148 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (21614797056980927391043137532454031936800000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16384258334045383368564379205383764081459038921 : Int) * 1 * (21614797056980927391043137532454031936800000000 : Int) = (16384258334045383368564379205383764081459038921 : Int) * 675462408030653980970098047889188498025000000 * (32 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082F04LogArgument / pow2z (5 : Int)) = N3.frac (16384258334045383368564379205383764081459038921) (21614797056980927391043137532454031936800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (21614797056980927391043137532454031936800000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (16384258334045383368564379205383764081459038921 : Int) * 3 ≤ (4 : Int) * 21614797056980927391043137532454031936800000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G021082F04LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (21614797056980927391043137532454031936800000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 21614797056980927391043137532454031936800000000 ≤ (16384258334045383368564379205383764081459038921 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G021082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (153 : Int) - 148 = 5 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G021082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G021082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 16384258334045383368564379205383764081459038921 : Int) - (Nat.log2 675462408030653980970098047889188498025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G021082F04LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS005G021082F04LogDown_exact : rdn (q11EdgeS005G021082F04LogArgument / pow2z q11EdgeS005G021082F04LogK) = q11EdgeS005G021082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G021082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G021082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G021082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F04LogArgument = N3.frac (16384258334045383368564379205383764081459038921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (21614797056980927391043137532454031936800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16384258334045383368564379205383764081459038921 : Int) * 1 * (21614797056980927391043137532454031936800000000 : Int) = (16384258334045383368564379205383764081459038921 : Int) * 675462408030653980970098047889188498025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082F04LogArgument / pow2z q11EdgeS005G021082F04LogK) = N3.frac (16384258334045383368564379205383764081459038921) (21614797056980927391043137532454031936800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (21614797056980927391043137532454031936800000000 : Nat) := by decide +kernel
  have hInt17 : (833442132409 : Int) * 21614797056980927391043137532454031936800000000 ≤ (16384258334045383368564379205383764081459038921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (16384258334045383368564379205383764081459038921 : Int) * 1099511627776 < ((833442132409 : Int)+1) * 21614797056980927391043137532454031936800000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G021082F04LogArgument / pow2z q11EdgeS005G021082F04LogK)) = N3.frac (833442132409) 1099511627776 := root129_rdn_cert (833442132409 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G021082F04LogDown = N3.frac (833442132409) (1099511627776) := by simp only [q11EdgeS005G021082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (833442132409 : Int) * 1099511627776 = (833442132409 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G021082F04LogArgument / pow2z q11EdgeS005G021082F04LogK)) = q11EdgeS005G021082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G021082F04LogUp_exact : rup (q11EdgeS005G021082F04LogArgument / pow2z q11EdgeS005G021082F04LogK) = q11EdgeS005G021082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G021082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G021082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G021082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F04LogArgument = N3.frac (16384258334045383368564379205383764081459038921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (21614797056980927391043137532454031936800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16384258334045383368564379205383764081459038921 : Int) * 1 * (21614797056980927391043137532454031936800000000 : Int) = (16384258334045383368564379205383764081459038921 : Int) * 675462408030653980970098047889188498025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082F04LogArgument / pow2z q11EdgeS005G021082F04LogK) = N3.frac (16384258334045383368564379205383764081459038921) (21614797056980927391043137532454031936800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (21614797056980927391043137532454031936800000000 : Nat) := by decide +kernel
  have hInt17 : ((833442132410 : Int)-1) * 21614797056980927391043137532454031936800000000 < (16384258334045383368564379205383764081459038921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (16384258334045383368564379205383764081459038921 : Int) * 1099511627776 ≤ (833442132410 : Int) * 21614797056980927391043137532454031936800000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G021082F04LogArgument / pow2z q11EdgeS005G021082F04LogK)) = N3.frac (833442132410) 1099511627776 := root129_rup_cert (833442132410 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G021082F04LogUp = N3.frac (416721066205) (549755813888) := by simp only [q11EdgeS005G021082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (833442132410 : Int) * 549755813888 = (416721066205 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G021082F04LogArgument / pow2z q11EdgeS005G021082F04LogK)) = q11EdgeS005G021082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G021082F04LogY_exact : logCoordinate q11EdgeS005G021082F04LogDown = q11EdgeS005G021082F04LogY := by
  have hBridge1 : q11EdgeS005G021082F04LogDown = N3.frac (833442132409) (1099511627776) := by simp only [q11EdgeS005G021082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((833442132409 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-266069495367 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G021082F04LogDown - (1 : Rat)) = N3.frac (-266069495367) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((833442132409 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1932953760185 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G021082F04LogDown + (1 : Rat)) = N3.frac (1932953760185) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1932953760185 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1932953760185 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-266069495367 : Int) * 1099511627776 * (1932953760185 : Int) = (-266069495367 : Int) * 1099511627776 * (1932953760185 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G021082F04LogDown - (1 : Rat)) / (q11EdgeS005G021082F04LogDown + (1 : Rat))) = N3.frac (-266069495367) (1932953760185) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G021082F04LogDown = ((q11EdgeS005G021082F04LogDown - (1 : Rat)) / (q11EdgeS005G021082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G021082F04LogDown = N3.frac (-266069495367) (1932953760185) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G021082F04LogY = N3.frac (-266069495367) (1932953760185) := by simp only [q11EdgeS005G021082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1932953760185 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1932953760185 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-266069495367 : Int) * 1932953760185 = (-266069495367 : Int) * 1932953760185 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G021082F04LogDown = q11EdgeS005G021082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G021082F04LogH0 : Rat := ((8060704920834243280588516252113341026447942080899221184284168999643775008819559704391178164588304098661434272520553846054724 : Rat) / 8009535589147950680871263434550530881599727587273364174385050302931588452271689028047133228690937278907927346152698623046875)
def q11EdgeS005G021082F04LogH1 : Rat := ((2168407135020491032981220699677888711454248366994119531267394125985838606660135616610302485898161323 : Rat) / 6431105885304970854692283378514248172690926511911038847558056634489334020424268872436338360700390625)
def q11EdgeS005G021082F04LogH2 : Rat := ((116325914993048992447161943466535857573183676777752983290673921739467776544 : Rat) / 573748384003150566648423428290138410911386943227105701391969669325226546875)
def q11EdgeS005G021082F04LogH3 : Rat := ((22265460125526086420027129668962458617743934118321 : Rat) / 153560156223714359050567316246017053245201924856875)
def q11EdgeS005G021082F04LogH4 : Rat := ((41736549416430285713758676 : Rat) / 369894713662319718632188275)
def q11EdgeS005G021082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G021082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G021082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G021082F04LogP1 : Rat := ((70792976364850034464689 : Rat) / 3736310239013330491234225)
def q11EdgeS005G021082F04LogP2 : Rat := ((5011645502594215600031350097812751114787866721 : Rat) / 13960014202155850822778846931456095749563811350625)
def q11EdgeS005G021082F04LogP3 : Rat := ((354789301614159277058148153551827679379004309337352274723977512714769 : Rat) / 52158944000286415149856675299103491901035176657009609217451788120475140625)
def q11EdgeS005G021082F04LogP4 : Rat := ((25116590643672827882583785732701685759708903884231829138909575086841763980973288358059291841 : Rat) / 194881996524393056202796466015583277960331106421546631744183534378464667285583905225343586687890625)
def q11EdgeS005G021082F04LogP5 : Rat := ((1778078207803144018123401288818817803501515969293253724925011977566140557393228537980662926961142012022986860302449 : Rat) / 728139599013450061897387584959139171054520689752124015853186391175598950206517184367921202608267025355266122377518056640625)
def q11EdgeS005G021082F04LogP6 : Rat := ((125875448539862882597443057102774404170590252925055094650029506491982374539257960908710831978967015719743474881767909986075509060350723361 : Rat) / 2720555439225014223524333903542311990309703227532747453334358224106255610736362704181756822030144994669608449396964229294544741429634508613525390625)
theorem q11EdgeS005G021082F04LogH6_exact : hsum (q11EdgeS005G021082F04LogY ^ 2) 6 0 = q11EdgeS005G021082F04LogH6 := by
  have hBridge1 : q11EdgeS005G021082F04LogY = N3.frac (-266069495367) (1932953760185) := by simp only [q11EdgeS005G021082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1932953760185 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1932953760185 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3736310239013330491234225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-266069495367 : Int) * (-266069495367 : Int) * (3736310239013330491234225 : Int) = (70792976364850034464689 : Int) * 1932953760185 * 1932953760185 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082F04LogY * q11EdgeS005G021082F04LogY) = N3.frac (70792976364850034464689) (3736310239013330491234225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F04LogY ^ 2) = (q11EdgeS005G021082F04LogY * q11EdgeS005G021082F04LogY) := pow_two q11EdgeS005G021082F04LogY
  have hBridge8 : (q11EdgeS005G021082F04LogY ^ 2) = N3.frac (70792976364850034464689) (3736310239013330491234225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G021082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G021082F04LogH5_exact : hsum (q11EdgeS005G021082F04LogY ^ 2) 5 1 = q11EdgeS005G021082F04LogH5 := by
  have hBridge1 : q11EdgeS005G021082F04LogY = N3.frac (-266069495367) (1932953760185) := by simp only [q11EdgeS005G021082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1932953760185 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1932953760185 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3736310239013330491234225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-266069495367 : Int) * (-266069495367 : Int) * (3736310239013330491234225 : Int) = (70792976364850034464689 : Int) * 1932953760185 * 1932953760185 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082F04LogY * q11EdgeS005G021082F04LogY) = N3.frac (70792976364850034464689) (3736310239013330491234225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F04LogY ^ 2) = (q11EdgeS005G021082F04LogY * q11EdgeS005G021082F04LogY) := pow_two q11EdgeS005G021082F04LogY
  have hBridge8 : (q11EdgeS005G021082F04LogY ^ 2) = N3.frac (70792976364850034464689) (3736310239013330491234225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3736310239013330491234225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (70792976364850034464689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3736310239013330491234225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082F04LogY ^ 2) * q11EdgeS005G021082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G021082F04LogY ^ 2) * q11EdgeS005G021082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G021082F04LogY ^ 2) * q11EdgeS005G021082F04LogH6)) = q11EdgeS005G021082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082F04LogY ^ 2) 5 0 q11EdgeS005G021082F04LogH6 q11EdgeS005G021082F04LogH5 q11EdgeS005G021082F04LogH6_exact hBridge32
theorem q11EdgeS005G021082F04LogH4_exact : hsum (q11EdgeS005G021082F04LogY ^ 2) 4 2 = q11EdgeS005G021082F04LogH4 := by
  have hBridge1 : q11EdgeS005G021082F04LogY = N3.frac (-266069495367) (1932953760185) := by simp only [q11EdgeS005G021082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1932953760185 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1932953760185 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3736310239013330491234225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-266069495367 : Int) * (-266069495367 : Int) * (3736310239013330491234225 : Int) = (70792976364850034464689 : Int) * 1932953760185 * 1932953760185 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082F04LogY * q11EdgeS005G021082F04LogY) = N3.frac (70792976364850034464689) (3736310239013330491234225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F04LogY ^ 2) = (q11EdgeS005G021082F04LogY * q11EdgeS005G021082F04LogY) := pow_two q11EdgeS005G021082F04LogY
  have hBridge8 : (q11EdgeS005G021082F04LogY ^ 2) = N3.frac (70792976364850034464689) (3736310239013330491234225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F04LogH4 = N3.frac (41736549416430285713758676) (369894713662319718632188275) := by simp only [q11EdgeS005G021082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3736310239013330491234225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (41099412629146635403576475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (70792976364850034464689 : Int) * (1 : Int) * (41099412629146635403576475 : Int) = (70792976364850034464689 : Int) * 3736310239013330491234225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082F04LogY ^ 2) * q11EdgeS005G021082F04LogH5) = N3.frac (70792976364850034464689) (41099412629146635403576475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (41099412629146635403576475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (369894713662319718632188275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 41099412629146635403576475 + (70792976364850034464689 : Int) * 9) * (369894713662319718632188275 : Int) = (41736549416430285713758676 : Int) * 9 * 41099412629146635403576475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G021082F04LogY ^ 2) * q11EdgeS005G021082F04LogH5)) = N3.frac (41736549416430285713758676) (369894713662319718632188275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (369894713662319718632188275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (369894713662319718632188275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (41736549416430285713758676 : Int) * 369894713662319718632188275 = (41736549416430285713758676 : Int) * 369894713662319718632188275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G021082F04LogY ^ 2) * q11EdgeS005G021082F04LogH5)) = q11EdgeS005G021082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082F04LogY ^ 2) 4 1 q11EdgeS005G021082F04LogH5 q11EdgeS005G021082F04LogH4 q11EdgeS005G021082F04LogH5_exact hBridge32
theorem q11EdgeS005G021082F04LogH3_exact : hsum (q11EdgeS005G021082F04LogY ^ 2) 3 3 = q11EdgeS005G021082F04LogH3 := by
  have hBridge1 : q11EdgeS005G021082F04LogY = N3.frac (-266069495367) (1932953760185) := by simp only [q11EdgeS005G021082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1932953760185 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1932953760185 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3736310239013330491234225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-266069495367 : Int) * (-266069495367 : Int) * (3736310239013330491234225 : Int) = (70792976364850034464689 : Int) * 1932953760185 * 1932953760185 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082F04LogY * q11EdgeS005G021082F04LogY) = N3.frac (70792976364850034464689) (3736310239013330491234225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F04LogY ^ 2) = (q11EdgeS005G021082F04LogY * q11EdgeS005G021082F04LogY) := pow_two q11EdgeS005G021082F04LogY
  have hBridge8 : (q11EdgeS005G021082F04LogY ^ 2) = N3.frac (70792976364850034464689) (3736310239013330491234225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F04LogH3 = N3.frac (22265460125526086420027129668962458617743934118321) (153560156223714359050567316246017053245201924856875) := by simp only [q11EdgeS005G021082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082F04LogH4 = N3.frac (41736549416430285713758676) (369894713662319718632188275) := by simp only [q11EdgeS005G021082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3736310239013330491234225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (369894713662319718632188275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (153560156223714359050567316246017053245201924856875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (70792976364850034464689 : Int) * (41736549416430285713758676 : Int) * (153560156223714359050567316246017053245201924856875 : Int) = (328294950709749412803227348102879582715087710196 : Int) * 3736310239013330491234225 * 369894713662319718632188275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082F04LogY ^ 2) * q11EdgeS005G021082F04LogH4) = N3.frac (328294950709749412803227348102879582715087710196) (153560156223714359050567316246017053245201924856875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (153560156223714359050567316246017053245201924856875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (153560156223714359050567316246017053245201924856875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 153560156223714359050567316246017053245201924856875 + (328294950709749412803227348102879582715087710196 : Int) * 7) * (153560156223714359050567316246017053245201924856875 : Int) = (22265460125526086420027129668962458617743934118321 : Int) * 7 * 153560156223714359050567316246017053245201924856875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G021082F04LogY ^ 2) * q11EdgeS005G021082F04LogH4)) = N3.frac (22265460125526086420027129668962458617743934118321) (153560156223714359050567316246017053245201924856875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (153560156223714359050567316246017053245201924856875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (153560156223714359050567316246017053245201924856875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (22265460125526086420027129668962458617743934118321 : Int) * 153560156223714359050567316246017053245201924856875 = (22265460125526086420027129668962458617743934118321 : Int) * 153560156223714359050567316246017053245201924856875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G021082F04LogY ^ 2) * q11EdgeS005G021082F04LogH4)) = q11EdgeS005G021082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082F04LogY ^ 2) 3 2 q11EdgeS005G021082F04LogH4 q11EdgeS005G021082F04LogH3 q11EdgeS005G021082F04LogH4_exact hBridge32
theorem q11EdgeS005G021082F04LogH2_exact : hsum (q11EdgeS005G021082F04LogY ^ 2) 2 4 = q11EdgeS005G021082F04LogH2 := by
  have hBridge1 : q11EdgeS005G021082F04LogY = N3.frac (-266069495367) (1932953760185) := by simp only [q11EdgeS005G021082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1932953760185 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1932953760185 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3736310239013330491234225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-266069495367 : Int) * (-266069495367 : Int) * (3736310239013330491234225 : Int) = (70792976364850034464689 : Int) * 1932953760185 * 1932953760185 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082F04LogY * q11EdgeS005G021082F04LogY) = N3.frac (70792976364850034464689) (3736310239013330491234225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F04LogY ^ 2) = (q11EdgeS005G021082F04LogY * q11EdgeS005G021082F04LogY) := pow_two q11EdgeS005G021082F04LogY
  have hBridge8 : (q11EdgeS005G021082F04LogY ^ 2) = N3.frac (70792976364850034464689) (3736310239013330491234225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F04LogH2 = N3.frac (116325914993048992447161943466535857573183676777752983290673921739467776544) (573748384003150566648423428290138410911386943227105701391969669325226546875) := by simp only [q11EdgeS005G021082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082F04LogH3 = N3.frac (22265460125526086420027129668962458617743934118321) (153560156223714359050567316246017053245201924856875) := by simp only [q11EdgeS005G021082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3736310239013330491234225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (153560156223714359050567316246017053245201924856875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (573748384003150566648423428290138410911386943227105701391969669325226546875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (70792976364850034464689 : Int) * (22265460125526086420027129668962458617743934118321 : Int) * (573748384003150566648423428290138410911386943227105701391969669325226546875 : Int) = (1576238192418879117477257808508175390906288132331843012279987874422467169 : Int) * 3736310239013330491234225 * 153560156223714359050567316246017053245201924856875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082F04LogY ^ 2) * q11EdgeS005G021082F04LogH3) = N3.frac (1576238192418879117477257808508175390906288132331843012279987874422467169) (573748384003150566648423428290138410911386943227105701391969669325226546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (573748384003150566648423428290138410911386943227105701391969669325226546875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (573748384003150566648423428290138410911386943227105701391969669325226546875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 573748384003150566648423428290138410911386943227105701391969669325226546875 + (1576238192418879117477257808508175390906288132331843012279987874422467169 : Int) * 5) * (573748384003150566648423428290138410911386943227105701391969669325226546875 : Int) = (116325914993048992447161943466535857573183676777752983290673921739467776544 : Int) * 5 * 573748384003150566648423428290138410911386943227105701391969669325226546875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G021082F04LogY ^ 2) * q11EdgeS005G021082F04LogH3)) = N3.frac (116325914993048992447161943466535857573183676777752983290673921739467776544) (573748384003150566648423428290138410911386943227105701391969669325226546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (573748384003150566648423428290138410911386943227105701391969669325226546875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (573748384003150566648423428290138410911386943227105701391969669325226546875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (116325914993048992447161943466535857573183676777752983290673921739467776544 : Int) * 573748384003150566648423428290138410911386943227105701391969669325226546875 = (116325914993048992447161943466535857573183676777752983290673921739467776544 : Int) * 573748384003150566648423428290138410911386943227105701391969669325226546875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G021082F04LogY ^ 2) * q11EdgeS005G021082F04LogH3)) = q11EdgeS005G021082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082F04LogY ^ 2) 2 3 q11EdgeS005G021082F04LogH3 q11EdgeS005G021082F04LogH2 q11EdgeS005G021082F04LogH3_exact hBridge32
theorem q11EdgeS005G021082F04LogH1_exact : hsum (q11EdgeS005G021082F04LogY ^ 2) 1 5 = q11EdgeS005G021082F04LogH1 := by
  have hBridge1 : q11EdgeS005G021082F04LogY = N3.frac (-266069495367) (1932953760185) := by simp only [q11EdgeS005G021082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1932953760185 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1932953760185 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3736310239013330491234225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-266069495367 : Int) * (-266069495367 : Int) * (3736310239013330491234225 : Int) = (70792976364850034464689 : Int) * 1932953760185 * 1932953760185 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082F04LogY * q11EdgeS005G021082F04LogY) = N3.frac (70792976364850034464689) (3736310239013330491234225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F04LogY ^ 2) = (q11EdgeS005G021082F04LogY * q11EdgeS005G021082F04LogY) := pow_two q11EdgeS005G021082F04LogY
  have hBridge8 : (q11EdgeS005G021082F04LogY ^ 2) = N3.frac (70792976364850034464689) (3736310239013330491234225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F04LogH1 = N3.frac (2168407135020491032981220699677888711454248366994119531267394125985838606660135616610302485898161323) (6431105885304970854692283378514248172690926511911038847558056634489334020424268872436338360700390625) := by simp only [q11EdgeS005G021082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082F04LogH2 = N3.frac (116325914993048992447161943466535857573183676777752983290673921739467776544) (573748384003150566648423428290138410911386943227105701391969669325226546875) := by simp only [q11EdgeS005G021082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3736310239013330491234225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (573748384003150566648423428290138410911386943227105701391969669325226546875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2143701961768323618230761126171416057563642170637012949186018878163111340141422957478779453566796875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (70792976364850034464689 : Int) * (116325914993048992447161943466535857573183676777752983290673921739467776544 : Int) * (2143701961768323618230761126171416057563642170637012949186018878163111340141422957478779453566796875 : Int) = (8235057750722471583486524502157551296868732119035527360458415940909088839570886377174344110454816 : Int) * 3736310239013330491234225 * 573748384003150566648423428290138410911386943227105701391969669325226546875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082F04LogY ^ 2) * q11EdgeS005G021082F04LogH2) = N3.frac (8235057750722471583486524502157551296868732119035527360458415940909088839570886377174344110454816) (2143701961768323618230761126171416057563642170637012949186018878163111340141422957478779453566796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2143701961768323618230761126171416057563642170637012949186018878163111340141422957478779453566796875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6431105885304970854692283378514248172690926511911038847558056634489334020424268872436338360700390625 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2143701961768323618230761126171416057563642170637012949186018878163111340141422957478779453566796875 + (8235057750722471583486524502157551296868732119035527360458415940909088839570886377174344110454816 : Int) * 3) * (6431105885304970854692283378514248172690926511911038847558056634489334020424268872436338360700390625 : Int) = (2168407135020491032981220699677888711454248366994119531267394125985838606660135616610302485898161323 : Int) * 3 * 2143701961768323618230761126171416057563642170637012949186018878163111340141422957478779453566796875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G021082F04LogY ^ 2) * q11EdgeS005G021082F04LogH2)) = N3.frac (2168407135020491032981220699677888711454248366994119531267394125985838606660135616610302485898161323) (6431105885304970854692283378514248172690926511911038847558056634489334020424268872436338360700390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6431105885304970854692283378514248172690926511911038847558056634489334020424268872436338360700390625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6431105885304970854692283378514248172690926511911038847558056634489334020424268872436338360700390625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2168407135020491032981220699677888711454248366994119531267394125985838606660135616610302485898161323 : Int) * 6431105885304970854692283378514248172690926511911038847558056634489334020424268872436338360700390625 = (2168407135020491032981220699677888711454248366994119531267394125985838606660135616610302485898161323 : Int) * 6431105885304970854692283378514248172690926511911038847558056634489334020424268872436338360700390625 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G021082F04LogY ^ 2) * q11EdgeS005G021082F04LogH2)) = q11EdgeS005G021082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082F04LogY ^ 2) 1 4 q11EdgeS005G021082F04LogH2 q11EdgeS005G021082F04LogH1 q11EdgeS005G021082F04LogH2_exact hBridge32
theorem q11EdgeS005G021082F04LogH0_exact : hsum (q11EdgeS005G021082F04LogY ^ 2) 0 6 = q11EdgeS005G021082F04LogH0 := by
  have hBridge1 : q11EdgeS005G021082F04LogY = N3.frac (-266069495367) (1932953760185) := by simp only [q11EdgeS005G021082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1932953760185 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1932953760185 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3736310239013330491234225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-266069495367 : Int) * (-266069495367 : Int) * (3736310239013330491234225 : Int) = (70792976364850034464689 : Int) * 1932953760185 * 1932953760185 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082F04LogY * q11EdgeS005G021082F04LogY) = N3.frac (70792976364850034464689) (3736310239013330491234225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F04LogY ^ 2) = (q11EdgeS005G021082F04LogY * q11EdgeS005G021082F04LogY) := pow_two q11EdgeS005G021082F04LogY
  have hBridge8 : (q11EdgeS005G021082F04LogY ^ 2) = N3.frac (70792976364850034464689) (3736310239013330491234225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F04LogH0 = N3.frac (8060704920834243280588516252113341026447942080899221184284168999643775008819559704391178164588304098661434272520553846054724) (8009535589147950680871263434550530881599727587273364174385050302931588452271689028047133228690937278907927346152698623046875) := by simp only [q11EdgeS005G021082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082F04LogH1 = N3.frac (2168407135020491032981220699677888711454248366994119531267394125985838606660135616610302485898161323) (6431105885304970854692283378514248172690926511911038847558056634489334020424268872436338360700390625) := by simp only [q11EdgeS005G021082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3736310239013330491234225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6431105885304970854692283378514248172690926511911038847558056634489334020424268872436338360700390625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8009535589147950680871263434550530881599727587273364174385050302931588452271689028047133228690937278907927346152698623046875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (70792976364850034464689 : Int) * (2168407135020491032981220699677888711454248366994119531267394125985838606660135616610302485898161323 : Int) * (8009535589147950680871263434550530881599727587273364174385050302931588452271689028047133228690937278907927346152698623046875 : Int) = (51169331686292599717252817562810144848214493625857009899118696712186556547870676344044935897366819753506926367855223007849 : Int) * 3736310239013330491234225 * 6431105885304970854692283378514248172690926511911038847558056634489334020424268872436338360700390625 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082F04LogY ^ 2) * q11EdgeS005G021082F04LogH1) = N3.frac (51169331686292599717252817562810144848214493625857009899118696712186556547870676344044935897366819753506926367855223007849) (8009535589147950680871263434550530881599727587273364174385050302931588452271689028047133228690937278907927346152698623046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8009535589147950680871263434550530881599727587273364174385050302931588452271689028047133228690937278907927346152698623046875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (8009535589147950680871263434550530881599727587273364174385050302931588452271689028047133228690937278907927346152698623046875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8009535589147950680871263434550530881599727587273364174385050302931588452271689028047133228690937278907927346152698623046875 + (51169331686292599717252817562810144848214493625857009899118696712186556547870676344044935897366819753506926367855223007849 : Int) * 1) * (8009535589147950680871263434550530881599727587273364174385050302931588452271689028047133228690937278907927346152698623046875 : Int) = (8060704920834243280588516252113341026447942080899221184284168999643775008819559704391178164588304098661434272520553846054724 : Int) * 1 * 8009535589147950680871263434550530881599727587273364174385050302931588452271689028047133228690937278907927346152698623046875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G021082F04LogY ^ 2) * q11EdgeS005G021082F04LogH1)) = N3.frac (8060704920834243280588516252113341026447942080899221184284168999643775008819559704391178164588304098661434272520553846054724) (8009535589147950680871263434550530881599727587273364174385050302931588452271689028047133228690937278907927346152698623046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8009535589147950680871263434550530881599727587273364174385050302931588452271689028047133228690937278907927346152698623046875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8009535589147950680871263434550530881599727587273364174385050302931588452271689028047133228690937278907927346152698623046875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8060704920834243280588516252113341026447942080899221184284168999643775008819559704391178164588304098661434272520553846054724 : Int) * 8009535589147950680871263434550530881599727587273364174385050302931588452271689028047133228690937278907927346152698623046875 = (8060704920834243280588516252113341026447942080899221184284168999643775008819559704391178164588304098661434272520553846054724 : Int) * 8009535589147950680871263434550530881599727587273364174385050302931588452271689028047133228690937278907927346152698623046875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G021082F04LogY ^ 2) * q11EdgeS005G021082F04LogH1)) = q11EdgeS005G021082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082F04LogY ^ 2) 0 5 q11EdgeS005G021082F04LogH1 q11EdgeS005G021082F04LogH0 q11EdgeS005G021082F04LogH1_exact hBridge32
theorem q11EdgeS005G021082F04LogP0_exact : (q11EdgeS005G021082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G021082F04LogP0 := by
  have hBridge1 : q11EdgeS005G021082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G021082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G021082F04LogP1_exact : (q11EdgeS005G021082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G021082F04LogP1 := by
  have hBridge1 : q11EdgeS005G021082F04LogP1 = N3.frac (70792976364850034464689) (3736310239013330491234225) := by simp only [q11EdgeS005G021082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082F04LogY = N3.frac (-266069495367) (1932953760185) := by simp only [q11EdgeS005G021082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1932953760185 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1932953760185 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3736310239013330491234225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-266069495367 : Int) * (-266069495367 : Int) * (3736310239013330491234225 : Int) = (70792976364850034464689 : Int) * 1932953760185 * 1932953760185 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082F04LogY * q11EdgeS005G021082F04LogY) = N3.frac (70792976364850034464689) (3736310239013330491234225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F04LogY ^ 2) = (q11EdgeS005G021082F04LogY * q11EdgeS005G021082F04LogY) := pow_two q11EdgeS005G021082F04LogY
  have hBridge10 : (q11EdgeS005G021082F04LogY ^ 2) = N3.frac (70792976364850034464689) (3736310239013330491234225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3736310239013330491234225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3736310239013330491234225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (70792976364850034464689 : Int) * (3736310239013330491234225 : Int) = (70792976364850034464689 : Int) * 1 * 3736310239013330491234225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082F04LogP0 * (q11EdgeS005G021082F04LogY ^ 2)) = N3.frac (70792976364850034464689) (3736310239013330491234225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3736310239013330491234225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3736310239013330491234225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (70792976364850034464689 : Int) * 3736310239013330491234225 = (70792976364850034464689 : Int) * 3736310239013330491234225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082F04LogP0 * (q11EdgeS005G021082F04LogY ^ 2)) = q11EdgeS005G021082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F04LogY ^ 2) 0 q11EdgeS005G021082F04LogP0 q11EdgeS005G021082F04LogP1 q11EdgeS005G021082F04LogP0_exact hBridge19
theorem q11EdgeS005G021082F04LogP2_exact : (q11EdgeS005G021082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G021082F04LogP2 := by
  have hBridge1 : q11EdgeS005G021082F04LogP2 = N3.frac (5011645502594215600031350097812751114787866721) (13960014202155850822778846931456095749563811350625) := by simp only [q11EdgeS005G021082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082F04LogP1 = N3.frac (70792976364850034464689) (3736310239013330491234225) := by simp only [q11EdgeS005G021082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082F04LogY = N3.frac (-266069495367) (1932953760185) := by simp only [q11EdgeS005G021082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1932953760185 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1932953760185 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3736310239013330491234225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-266069495367 : Int) * (-266069495367 : Int) * (3736310239013330491234225 : Int) = (70792976364850034464689 : Int) * 1932953760185 * 1932953760185 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082F04LogY * q11EdgeS005G021082F04LogY) = N3.frac (70792976364850034464689) (3736310239013330491234225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F04LogY ^ 2) = (q11EdgeS005G021082F04LogY * q11EdgeS005G021082F04LogY) := pow_two q11EdgeS005G021082F04LogY
  have hBridge10 : (q11EdgeS005G021082F04LogY ^ 2) = N3.frac (70792976364850034464689) (3736310239013330491234225) := hBridge9.trans hBridge8
  have hInt11 : (3736310239013330491234225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3736310239013330491234225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13960014202155850822778846931456095749563811350625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (70792976364850034464689 : Int) * (70792976364850034464689 : Int) * (13960014202155850822778846931456095749563811350625 : Int) = (5011645502594215600031350097812751114787866721 : Int) * 3736310239013330491234225 * 3736310239013330491234225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082F04LogP1 * (q11EdgeS005G021082F04LogY ^ 2)) = N3.frac (5011645502594215600031350097812751114787866721) (13960014202155850822778846931456095749563811350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13960014202155850822778846931456095749563811350625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13960014202155850822778846931456095749563811350625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5011645502594215600031350097812751114787866721 : Int) * 13960014202155850822778846931456095749563811350625 = (5011645502594215600031350097812751114787866721 : Int) * 13960014202155850822778846931456095749563811350625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082F04LogP1 * (q11EdgeS005G021082F04LogY ^ 2)) = q11EdgeS005G021082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F04LogY ^ 2) 1 q11EdgeS005G021082F04LogP1 q11EdgeS005G021082F04LogP2 q11EdgeS005G021082F04LogP1_exact hBridge19
theorem q11EdgeS005G021082F04LogP3_exact : (q11EdgeS005G021082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G021082F04LogP3 := by
  have hBridge1 : q11EdgeS005G021082F04LogP3 = N3.frac (354789301614159277058148153551827679379004309337352274723977512714769) (52158944000286415149856675299103491901035176657009609217451788120475140625) := by simp only [q11EdgeS005G021082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082F04LogP2 = N3.frac (5011645502594215600031350097812751114787866721) (13960014202155850822778846931456095749563811350625) := by simp only [q11EdgeS005G021082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082F04LogY = N3.frac (-266069495367) (1932953760185) := by simp only [q11EdgeS005G021082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1932953760185 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1932953760185 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3736310239013330491234225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-266069495367 : Int) * (-266069495367 : Int) * (3736310239013330491234225 : Int) = (70792976364850034464689 : Int) * 1932953760185 * 1932953760185 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082F04LogY * q11EdgeS005G021082F04LogY) = N3.frac (70792976364850034464689) (3736310239013330491234225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F04LogY ^ 2) = (q11EdgeS005G021082F04LogY * q11EdgeS005G021082F04LogY) := pow_two q11EdgeS005G021082F04LogY
  have hBridge10 : (q11EdgeS005G021082F04LogY ^ 2) = N3.frac (70792976364850034464689) (3736310239013330491234225) := hBridge9.trans hBridge8
  have hInt11 : (13960014202155850822778846931456095749563811350625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3736310239013330491234225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (52158944000286415149856675299103491901035176657009609217451788120475140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5011645502594215600031350097812751114787866721 : Int) * (70792976364850034464689 : Int) * (52158944000286415149856675299103491901035176657009609217451788120475140625 : Int) = (354789301614159277058148153551827679379004309337352274723977512714769 : Int) * 13960014202155850822778846931456095749563811350625 * 3736310239013330491234225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082F04LogP2 * (q11EdgeS005G021082F04LogY ^ 2)) = N3.frac (354789301614159277058148153551827679379004309337352274723977512714769) (52158944000286415149856675299103491901035176657009609217451788120475140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52158944000286415149856675299103491901035176657009609217451788120475140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (52158944000286415149856675299103491901035176657009609217451788120475140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (354789301614159277058148153551827679379004309337352274723977512714769 : Int) * 52158944000286415149856675299103491901035176657009609217451788120475140625 = (354789301614159277058148153551827679379004309337352274723977512714769 : Int) * 52158944000286415149856675299103491901035176657009609217451788120475140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082F04LogP2 * (q11EdgeS005G021082F04LogY ^ 2)) = q11EdgeS005G021082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F04LogY ^ 2) 2 q11EdgeS005G021082F04LogP2 q11EdgeS005G021082F04LogP3 q11EdgeS005G021082F04LogP2_exact hBridge19
theorem q11EdgeS005G021082F04LogP4_exact : (q11EdgeS005G021082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G021082F04LogP4 := by
  have hBridge1 : q11EdgeS005G021082F04LogP4 = N3.frac (25116590643672827882583785732701685759708903884231829138909575086841763980973288358059291841) (194881996524393056202796466015583277960331106421546631744183534378464667285583905225343586687890625) := by simp only [q11EdgeS005G021082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082F04LogP3 = N3.frac (354789301614159277058148153551827679379004309337352274723977512714769) (52158944000286415149856675299103491901035176657009609217451788120475140625) := by simp only [q11EdgeS005G021082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082F04LogY = N3.frac (-266069495367) (1932953760185) := by simp only [q11EdgeS005G021082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1932953760185 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1932953760185 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3736310239013330491234225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-266069495367 : Int) * (-266069495367 : Int) * (3736310239013330491234225 : Int) = (70792976364850034464689 : Int) * 1932953760185 * 1932953760185 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082F04LogY * q11EdgeS005G021082F04LogY) = N3.frac (70792976364850034464689) (3736310239013330491234225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F04LogY ^ 2) = (q11EdgeS005G021082F04LogY * q11EdgeS005G021082F04LogY) := pow_two q11EdgeS005G021082F04LogY
  have hBridge10 : (q11EdgeS005G021082F04LogY ^ 2) = N3.frac (70792976364850034464689) (3736310239013330491234225) := hBridge9.trans hBridge8
  have hInt11 : (52158944000286415149856675299103491901035176657009609217451788120475140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3736310239013330491234225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (194881996524393056202796466015583277960331106421546631744183534378464667285583905225343586687890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (354789301614159277058148153551827679379004309337352274723977512714769 : Int) * (70792976364850034464689 : Int) * (194881996524393056202796466015583277960331106421546631744183534378464667285583905225343586687890625 : Int) = (25116590643672827882583785732701685759708903884231829138909575086841763980973288358059291841 : Int) * 52158944000286415149856675299103491901035176657009609217451788120475140625 * 3736310239013330491234225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082F04LogP3 * (q11EdgeS005G021082F04LogY ^ 2)) = N3.frac (25116590643672827882583785732701685759708903884231829138909575086841763980973288358059291841) (194881996524393056202796466015583277960331106421546631744183534378464667285583905225343586687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (194881996524393056202796466015583277960331106421546631744183534378464667285583905225343586687890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (194881996524393056202796466015583277960331106421546631744183534378464667285583905225343586687890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (25116590643672827882583785732701685759708903884231829138909575086841763980973288358059291841 : Int) * 194881996524393056202796466015583277960331106421546631744183534378464667285583905225343586687890625 = (25116590643672827882583785732701685759708903884231829138909575086841763980973288358059291841 : Int) * 194881996524393056202796466015583277960331106421546631744183534378464667285583905225343586687890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082F04LogP3 * (q11EdgeS005G021082F04LogY ^ 2)) = q11EdgeS005G021082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F04LogY ^ 2) 3 q11EdgeS005G021082F04LogP3 q11EdgeS005G021082F04LogP4 q11EdgeS005G021082F04LogP3_exact hBridge19
theorem q11EdgeS005G021082F04LogP5_exact : (q11EdgeS005G021082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G021082F04LogP5 := by
  have hBridge1 : q11EdgeS005G021082F04LogP5 = N3.frac (1778078207803144018123401288818817803501515969293253724925011977566140557393228537980662926961142012022986860302449) (728139599013450061897387584959139171054520689752124015853186391175598950206517184367921202608267025355266122377518056640625) := by simp only [q11EdgeS005G021082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082F04LogP4 = N3.frac (25116590643672827882583785732701685759708903884231829138909575086841763980973288358059291841) (194881996524393056202796466015583277960331106421546631744183534378464667285583905225343586687890625) := by simp only [q11EdgeS005G021082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082F04LogY = N3.frac (-266069495367) (1932953760185) := by simp only [q11EdgeS005G021082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1932953760185 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1932953760185 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3736310239013330491234225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-266069495367 : Int) * (-266069495367 : Int) * (3736310239013330491234225 : Int) = (70792976364850034464689 : Int) * 1932953760185 * 1932953760185 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082F04LogY * q11EdgeS005G021082F04LogY) = N3.frac (70792976364850034464689) (3736310239013330491234225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F04LogY ^ 2) = (q11EdgeS005G021082F04LogY * q11EdgeS005G021082F04LogY) := pow_two q11EdgeS005G021082F04LogY
  have hBridge10 : (q11EdgeS005G021082F04LogY ^ 2) = N3.frac (70792976364850034464689) (3736310239013330491234225) := hBridge9.trans hBridge8
  have hInt11 : (194881996524393056202796466015583277960331106421546631744183534378464667285583905225343586687890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3736310239013330491234225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (728139599013450061897387584959139171054520689752124015853186391175598950206517184367921202608267025355266122377518056640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (25116590643672827882583785732701685759708903884231829138909575086841763980973288358059291841 : Int) * (70792976364850034464689 : Int) * (728139599013450061897387584959139171054520689752124015853186391175598950206517184367921202608267025355266122377518056640625 : Int) = (1778078207803144018123401288818817803501515969293253724925011977566140557393228537980662926961142012022986860302449 : Int) * 194881996524393056202796466015583277960331106421546631744183534378464667285583905225343586687890625 * 3736310239013330491234225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082F04LogP4 * (q11EdgeS005G021082F04LogY ^ 2)) = N3.frac (1778078207803144018123401288818817803501515969293253724925011977566140557393228537980662926961142012022986860302449) (728139599013450061897387584959139171054520689752124015853186391175598950206517184367921202608267025355266122377518056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (728139599013450061897387584959139171054520689752124015853186391175598950206517184367921202608267025355266122377518056640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (728139599013450061897387584959139171054520689752124015853186391175598950206517184367921202608267025355266122377518056640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1778078207803144018123401288818817803501515969293253724925011977566140557393228537980662926961142012022986860302449 : Int) * 728139599013450061897387584959139171054520689752124015853186391175598950206517184367921202608267025355266122377518056640625 = (1778078207803144018123401288818817803501515969293253724925011977566140557393228537980662926961142012022986860302449 : Int) * 728139599013450061897387584959139171054520689752124015853186391175598950206517184367921202608267025355266122377518056640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082F04LogP4 * (q11EdgeS005G021082F04LogY ^ 2)) = q11EdgeS005G021082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F04LogY ^ 2) 4 q11EdgeS005G021082F04LogP4 q11EdgeS005G021082F04LogP5 q11EdgeS005G021082F04LogP4_exact hBridge19
theorem q11EdgeS005G021082F04LogP6_exact : (q11EdgeS005G021082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G021082F04LogP6 := by
  have hBridge1 : q11EdgeS005G021082F04LogP6 = N3.frac (125875448539862882597443057102774404170590252925055094650029506491982374539257960908710831978967015719743474881767909986075509060350723361) (2720555439225014223524333903542311990309703227532747453334358224106255610736362704181756822030144994669608449396964229294544741429634508613525390625) := by simp only [q11EdgeS005G021082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082F04LogP5 = N3.frac (1778078207803144018123401288818817803501515969293253724925011977566140557393228537980662926961142012022986860302449) (728139599013450061897387584959139171054520689752124015853186391175598950206517184367921202608267025355266122377518056640625) := by simp only [q11EdgeS005G021082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082F04LogY = N3.frac (-266069495367) (1932953760185) := by simp only [q11EdgeS005G021082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1932953760185 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1932953760185 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3736310239013330491234225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-266069495367 : Int) * (-266069495367 : Int) * (3736310239013330491234225 : Int) = (70792976364850034464689 : Int) * 1932953760185 * 1932953760185 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082F04LogY * q11EdgeS005G021082F04LogY) = N3.frac (70792976364850034464689) (3736310239013330491234225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F04LogY ^ 2) = (q11EdgeS005G021082F04LogY * q11EdgeS005G021082F04LogY) := pow_two q11EdgeS005G021082F04LogY
  have hBridge10 : (q11EdgeS005G021082F04LogY ^ 2) = N3.frac (70792976364850034464689) (3736310239013330491234225) := hBridge9.trans hBridge8
  have hInt11 : (728139599013450061897387584959139171054520689752124015853186391175598950206517184367921202608267025355266122377518056640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3736310239013330491234225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2720555439225014223524333903542311990309703227532747453334358224106255610736362704181756822030144994669608449396964229294544741429634508613525390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1778078207803144018123401288818817803501515969293253724925011977566140557393228537980662926961142012022986860302449 : Int) * (70792976364850034464689 : Int) * (2720555439225014223524333903542311990309703227532747453334358224106255610736362704181756822030144994669608449396964229294544741429634508613525390625 : Int) = (125875448539862882597443057102774404170590252925055094650029506491982374539257960908710831978967015719743474881767909986075509060350723361 : Int) * 728139599013450061897387584959139171054520689752124015853186391175598950206517184367921202608267025355266122377518056640625 * 3736310239013330491234225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082F04LogP5 * (q11EdgeS005G021082F04LogY ^ 2)) = N3.frac (125875448539862882597443057102774404170590252925055094650029506491982374539257960908710831978967015719743474881767909986075509060350723361) (2720555439225014223524333903542311990309703227532747453334358224106255610736362704181756822030144994669608449396964229294544741429634508613525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2720555439225014223524333903542311990309703227532747453334358224106255610736362704181756822030144994669608449396964229294544741429634508613525390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2720555439225014223524333903542311990309703227532747453334358224106255610736362704181756822030144994669608449396964229294544741429634508613525390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (125875448539862882597443057102774404170590252925055094650029506491982374539257960908710831978967015719743474881767909986075509060350723361 : Int) * 2720555439225014223524333903542311990309703227532747453334358224106255610736362704181756822030144994669608449396964229294544741429634508613525390625 = (125875448539862882597443057102774404170590252925055094650029506491982374539257960908710831978967015719743474881767909986075509060350723361 : Int) * 2720555439225014223524333903542311990309703227532747453334358224106255610736362704181756822030144994669608449396964229294544741429634508613525390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082F04LogP5 * (q11EdgeS005G021082F04LogY ^ 2)) = q11EdgeS005G021082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F04LogY ^ 2) 5 q11EdgeS005G021082F04LogP5 q11EdgeS005G021082F04LogP6 q11EdgeS005G021082F04LogP5_exact hBridge19
def q11EdgeS005G021082F04LogPositive : QI := ⟨((1752994703365 : Rat) / 549755813888), ((3505989406761 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G021082F04LogPositive_exact : logPos q11EdgeS005G021082F04LogArgument q11EdgeS005G021082F04LogK = q11EdgeS005G021082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G021082F04LogArgument q11EdgeS005G021082F04LogK q11EdgeS005G021082F04LogDown q11EdgeS005G021082F04LogUp q11EdgeS005G021082F04LogY q11EdgeS005G021082F04LogH0 q11EdgeS005G021082F04LogP6 q11EdgeS005G021082F04LogPositive
    q11EdgeS005G021082F04LogDown_exact q11EdgeS005G021082F04LogUp_exact q11EdgeS005G021082F04LogY_exact q11EdgeS005G021082F04LogH0_exact q11EdgeS005G021082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082F04LogDown = N3.frac (833442132409) (1099511627776) := by simp only [q11EdgeS005G021082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G021082F04LogUp = N3.frac (416721066205) (549755813888) := by simp only [q11EdgeS005G021082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G021082F04LogY = N3.frac (-266069495367) (1932953760185) := by simp only [q11EdgeS005G021082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G021082F04LogH0 = N3.frac (8060704920834243280588516252113341026447942080899221184284168999643775008819559704391178164588304098661434272520553846054724) (8009535589147950680871263434550530881599727587273364174385050302931588452271689028047133228690937278907927346152698623046875) := by simp only [q11EdgeS005G021082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G021082F04LogP6 = N3.frac (125875448539862882597443057102774404170590252925055094650029506491982374539257960908710831978967015719743474881767909986075509060350723361) (2720555439225014223524333903542311990309703227532747453334358224106255610736362704181756822030144994669608449396964229294544741429634508613525390625) := by simp only [q11EdgeS005G021082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (833442132409 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G021082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1932953760185 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-266069495367 : Int) * 1 < (0 : Int) * 1932953760185 := by decide +kernel
  have hBridge16 : q11EdgeS005G021082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G021082F04LogY) = N3.frac (266069495367) (1932953760185) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-266069495367) (1932953760185))
  have hInt18 : (1932953760185 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8009535589147950680871263434550530881599727587273364174385050302931588452271689028047133228690937278907927346152698623046875 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15482061934379110548877039607726146312976156467891727032372451043101987227633485711984714101807806738497070254150646896603528932763671875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-266069495367 : Int) * (8060704920834243280588516252113341026447942080899221184284168999643775008819559704391178164588304098661434272520553846054724 : Int) * (15482061934379110548877039607726146312976156467891727032372451043101987227633485711984714101807806738497070254150646896603528932763671875 : Int) = (-2144707690588660794319497105975074794195381749960499670085804956862164419359506224906488468218599340841185597073982516955131418546463708 : Int) * 1932953760185 * 8009535589147950680871263434550530881599727587273364174385050302931588452271689028047133228690937278907927346152698623046875 := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082F04LogY * q11EdgeS005G021082F04LogH0) = N3.frac (-2144707690588660794319497105975074794195381749960499670085804956862164419359506224906488468218599340841185597073982516955131418546463708) (15482061934379110548877039607726146312976156467891727032372451043101987227633485711984714101807806738497070254150646896603528932763671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (15482061934379110548877039607726146312976156467891727032372451043101987227633485711984714101807806738497070254150646896603528932763671875 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15482061934379110548877039607726146312976156467891727032372451043101987227633485711984714101807806738497070254150646896603528932763671875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-2144707690588660794319497105975074794195381749960499670085804956862164419359506224906488468218599340841185597073982516955131418546463708 : Int) * (15482061934379110548877039607726146312976156467891727032372451043101987227633485711984714101807806738497070254150646896603528932763671875 : Int) = (-4289415381177321588638994211950149588390763499920999340171609913724328838719012449812976936437198681682371194147965033910262837092927416 : Int) * 1 * 15482061934379110548877039607726146312976156467891727032372451043101987227633485711984714101807806738497070254150646896603528932763671875 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G021082F04LogY * q11EdgeS005G021082F04LogH0)) = N3.frac (-4289415381177321588638994211950149588390763499920999340171609913724328838719012449812976936437198681682371194147965033910262837092927416) (15482061934379110548877039607726146312976156467891727032372451043101987227633485711984714101807806738497070254150646896603528932763671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1932953760185 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2720555439225014223524333903542311990309703227532747453334358224106255610736362704181756822030144994669608449396964229294544741429634508613525390625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5258707866041745485671469301699591052917552136350854810146630545339965693753605945758121672822444612867376434003509302738830787854130576014748674757564697265625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (266069495367 : Int) * (125875448539862882597443057102774404170590252925055094650029506491982374539257960908710831978967015719743474881767909986075509060350723361 : Int) * (5258707866041745485671469301699591052917552136350854810146630545339965693753605945758121672822444612867376434003509302738830787854130576014748674757564697265625 : Int) = (33491617072096094156075640407852950773313048778298304704205772263981800825118754789618103819170479830490102660483027798809390692445153312694688168487 : Int) * 1932953760185 * 2720555439225014223524333903542311990309703227532747453334358224106255610736362704181756822030144994669608449396964229294544741429634508613525390625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G021082F04LogY) * q11EdgeS005G021082F04LogP6) = N3.frac (33491617072096094156075640407852950773313048778298304704205772263981800825118754789618103819170479830490102660483027798809390692445153312694688168487) (5258707866041745485671469301699591052917552136350854810146630545339965693753605945758121672822444612867376434003509302738830787854130576014748674757564697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1932953760185 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1932953760185 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3736310239013330491234225 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-266069495367 : Int) * (-266069495367 : Int) * (3736310239013330491234225 : Int) = (70792976364850034464689 : Int) * 1932953760185 * 1932953760185 := by decide +kernel
  have hBridge37 : (q11EdgeS005G021082F04LogY * q11EdgeS005G021082F04LogY) = N3.frac (70792976364850034464689) (3736310239013330491234225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G021082F04LogY ^ 2) = (q11EdgeS005G021082F04LogY * q11EdgeS005G021082F04LogY) := pow_two q11EdgeS005G021082F04LogY
  have hBridge39 : (q11EdgeS005G021082F04LogY ^ 2) = N3.frac (70792976364850034464689) (3736310239013330491234225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3736310239013330491234225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3736310239013330491234225 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3736310239013330491234225 - (70792976364850034464689 : Int) * 1) * (3736310239013330491234225 : Int) = (3665517262648480456769536 : Int) * 1 * 3736310239013330491234225 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G021082F04LogY ^ 2)) = N3.frac (3665517262648480456769536) (3736310239013330491234225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5258707866041745485671469301699591052917552136350854810146630545339965693753605945758121672822444612867376434003509302738830787854130576014748674757564697265625 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3736310239013330491234225 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5159069571078141414914135917811132184276428196654792597880131650908743825204207645845163570808439557540796076564104417032608483678562738915352615321600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3665517262648480456769536 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (33491617072096094156075640407852950773313048778298304704205772263981800825118754789618103819170479830490102660483027798809390692445153312694688168487 : Int) * 3736310239013330491234225 * (5159069571078141414914135917811132184276428196654792597880131650908743825204207645845163570808439557540796076564104417032608483678562738915352615321600000000000 : Int) = (33491617072096094156075640407852950773313048778298304704205772263981800825118754789618103819170479830490102660483027798809390692445153312694688168487 : Int) * 5258707866041745485671469301699591052917552136350854810146630545339965693753605945758121672822444612867376434003509302738830787854130576014748674757564697265625 * (3665517262648480456769536 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G021082F04LogY) * q11EdgeS005G021082F04LogP6) / ((1 : Rat) - (q11EdgeS005G021082F04LogY ^ 2))) = N3.frac (33491617072096094156075640407852950773313048778298304704205772263981800825118754789618103819170479830490102660483027798809390692445153312694688168487) (5159069571078141414914135917811132184276428196654792597880131650908743825204207645845163570808439557540796076564104417032608483678562738915352615321600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (5159069571078141414914135917811132184276428196654792597880131650908743825204207645845163570808439557540796076564104417032608483678562738915352615321600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2579534785539070707457067958905566092138214098327396298940065825454371912602103822922581785404219778770398038282052208516304241839281369457676307660800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (33491617072096094156075640407852950773313048778298304704205772263981800825118754789618103819170479830490102660483027798809390692445153312694688168487 : Int) * (2579534785539070707457067958905566092138214098327396298940065825454371912602103822922581785404219778770398038282052208516304241839281369457676307660800000000000 : Int) = (33491617072096094156075640407852950773313048778298304704205772263981800825118754789618103819170479830490102660483027798809390692445153312694688168487 : Int) * 1 * 5159069571078141414914135917811132184276428196654792597880131650908743825204207645845163570808439557540796076564104417032608483678562738915352615321600000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G021082F04LogY) * q11EdgeS005G021082F04LogP6) / ((1 : Rat) - (q11EdgeS005G021082F04LogY ^ 2)))) = N3.frac (33491617072096094156075640407852950773313048778298304704205772263981800825118754789618103819170479830490102660483027798809390692445153312694688168487) (2579534785539070707457067958905566092138214098327396298940065825454371912602103822922581785404219778770398038282052208516304241839281369457676307660800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS005G021082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS005G021082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G021082F04LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G021082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((416721066205 : Int) * 1099511627776 - (833442132409 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G021082F04LogUp - q11EdgeS005G021082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (833442132409 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (833442132409 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (833442132409 : Int) = (1 : Int) * 1099511627776 * (833442132409 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G021082F04LogUp - q11EdgeS005G021082F04LogDown) / q11EdgeS005G021082F04LogDown) = N3.frac (1) (833442132409) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (15482061934379110548877039607726146312976156467891727032372451043101987227633485711984714101807806738497070254150646896603528932763671875 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2579534785539070707457067958905566092138214098327396298940065825454371912602103822922581785404219778770398038282052208516304241839281369457676307660800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (5674976528185955556405549509592245402704071016320271857668144815999618207724628410429679927889283513294875684220514858735869332046419012806887876853760000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-4289415381177321588638994211950149588390763499920999340171609913724328838719012449812976936437198681682371194147965033910262837092927416 : Int) * 2579534785539070707457067958905566092138214098327396298940065825454371912602103822922581785404219778770398038282052208516304241839281369457676307660800000000000 - (33491617072096094156075640407852950773313048778298304704205772263981800825118754789618103819170479830490102660483027798809390692445153312694688168487 : Int) * 15482061934379110548877039607726146312976156467891727032372451043101987227633485711984714101807806738497070254150646896603528932763671875) * (5674976528185955556405549509592245402704071016320271857668144815999618207724628410429679927889283513294875684220514858735869332046419012806887876853760000000000 : Int) = (-1572292612711219978732775331708395482068299403156797072508100908134477592084092715072920900404689719368968200572982051635057249581705706470789167258700782770569 : Int) * 15482061934379110548877039607726146312976156467891727032372451043101987227633485711984714101807806738497070254150646896603528932763671875 * 2579534785539070707457067958905566092138214098327396298940065825454371912602103822922581785404219778770398038282052208516304241839281369457676307660800000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G021082F04LogY * q11EdgeS005G021082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082F04LogY) * q11EdgeS005G021082F04LogP6) / ((1 : Rat) - (q11EdgeS005G021082F04LogY ^ 2))))) = N3.frac (-1572292612711219978732775331708395482068299403156797072508100908134477592084092715072920900404689719368968200572982051635057249581705706470789167258700782770569) (5674976528185955556405549509592245402704071016320271857668144815999618207724628410429679927889283513294875684220514858735869332046419012806887876853760000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G021082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5674976528185955556405549509592245402704071016320271857668144815999618207724628410429679927889283513294875684220514858735869332046419012806887876853760000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (55419692658065972230522944429611771510781943518752654860040476718746271559810824320602343045793784309520270353715965417342473945765810671942264422400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-1572292612711219978732775331708395482068299403156797072508100908134477592084092715072920900404689719368968200572982051635057249581705706470789167258700782770569 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 5674976528185955556405549509592245402704071016320271857668144815999618207724628410429679927889283513294875684220514858735869332046419012806887876853760000000000) * (55419692658065972230522944429611771510781943518752654860040476718746271559810824320602343045793784309520270353715965417342473945765810671942264422400000000000000000000 : Int) = (176715598521177641688993155191791238809725282244711807333662698023750266427901982700237552980835853160609426436707029312268580052442393805690116743096453990058156038079 : Int) * 5674976528185955556405549509592245402704071016320271857668144815999618207724628410429679927889283513294875684220514858735869332046419012806887876853760000000000 * 200000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G021082F04LogY * q11EdgeS005G021082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082F04LogY) * q11EdgeS005G021082F04LogP6) / ((1 : Rat) - (q11EdgeS005G021082F04LogY ^ 2))))) + ((q11EdgeS005G021082F04LogK : Rat) * L2.lo)) = N3.frac (176715598521177641688993155191791238809725282244711807333662698023750266427901982700237552980835853160609426436707029312268580052442393805690116743096453990058156038079) (55419692658065972230522944429611771510781943518752654860040476718746271559810824320602343045793784309520270353715965417342473945765810671942264422400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (15482061934379110548877039607726146312976156467891727032372451043101987227633485711984714101807806738497070254150646896603528932763671875 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2579534785539070707457067958905566092138214098327396298940065825454371912602103822922581785404219778770398038282052208516304241839281369457676307660800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (28374882640929777782027747547961227013520355081601359288340724079998091038623142052148399639446417566474378421102574293679346660232095064034439384268800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-4289415381177321588638994211950149588390763499920999340171609913724328838719012449812976936437198681682371194147965033910262837092927416 : Int) * 2579534785539070707457067958905566092138214098327396298940065825454371912602103822922581785404219778770398038282052208516304241839281369457676307660800000000000 + (33491617072096094156075640407852950773313048778298304704205772263981800825118754789618103819170479830490102660483027798809390692445153312694688168487 : Int) * 15482061934379110548877039607726146312976156467891727032372451043101987227633485711984714101807806738497070254150646896603528932763671875) * (28374882640929777782027747547961227013520355081601359288340724079998091038623142052148399639446417566474378421102574293679346660232095064034439384268800000000000 : Int) = (-7861463062819284318077762587108313321368732098771098289417941837179860970612863957211991896651850312823090446594127999644659636334721937120152463414220774146131 : Int) * 15482061934379110548877039607726146312976156467891727032372451043101987227633485711984714101807806738497070254150646896603528932763671875 * 2579534785539070707457067958905566092138214098327396298940065825454371912602103822922581785404219778770398038282052208516304241839281369457676307660800000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G021082F04LogY * q11EdgeS005G021082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082F04LogY) * q11EdgeS005G021082F04LogP6) / ((1 : Rat) - (q11EdgeS005G021082F04LogY ^ 2))))) = N3.frac (-7861463062819284318077762587108313321368732098771098289417941837179860970612863957211991896651850312823090446594127999644659636334721937120152463414220774146131) (28374882640929777782027747547961227013520355081601359288340724079998091038623142052148399639446417566474378421102574293679346660232095064034439384268800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (28374882640929777782027747547961227013520355081601359288340724079998091038623142052148399639446417566474378421102574293679346660232095064034439384268800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (833442132409 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (28374882640929777782027747547961227013520355081601359288340724079998091038623142052148399639446417566474378421102574293679346660232095064034439384268800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-7861463062819284318077762587108313321368732098771098289417941837179860970612863957211991896651850312823090446594127999644659636334721937120152463414220774146131 : Int) * 833442132409 + (1 : Int) * 28374882640929777782027747547961227013520355081601359288340724079998091038623142052148399639446417566474378421102574293679346660232095064034439384268800000000000) * (28374882640929777782027747547961227013520355081601359288340724079998091038623142052148399639446417566474378421102574293679346660232095064034439384268800000000000 : Int) = (-7861463062785238903840166540837339628112806099493866380319766430243285579625864086985920586004832010195673079851429329086763220755506039395014669571020774146131 : Int) * 28374882640929777782027747547961227013520355081601359288340724079998091038623142052148399639446417566474378421102574293679346660232095064034439384268800000000000 * 833442132409 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G021082F04LogY * q11EdgeS005G021082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082F04LogY) * q11EdgeS005G021082F04LogP6) / ((1 : Rat) - (q11EdgeS005G021082F04LogY ^ 2))))) + ((q11EdgeS005G021082F04LogUp - q11EdgeS005G021082F04LogDown) / q11EdgeS005G021082F04LogDown)) = N3.frac (-7861463062785238903840166540837339628112806099493866380319766430243285579625864086985920586004832010195673079851429329086763220755506039395014669571020774146131) (28374882640929777782027747547961227013520355081601359288340724079998091038623142052148399639446417566474378421102574293679346660232095064034439384268800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G021082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (28374882640929777782027747547961227013520355081601359288340724079998091038623142052148399639446417566474378421102574293679346660232095064034439384268800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (55419692658065972230522944429611771510781943518752654860040476718746271559810824320602343045793784309520270353715965417342473945765810671942264422400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-7861463062785238903840166540837339628112806099493866380319766430243285579625864086985920586004832010195673079851429329086763220755506039395014669571020774146131 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 28374882640929777782027747547961227013520355081601359288340724079998091038623142052148399639446417566474378421102574293679346660232095064034439384268800000000000) * (55419692658065972230522944429611771510781943518752654860040476718746271559810824320602343045793784309520270353715965417342473945765810671942264422400000000000000000000 : Int) = (176715598522683229560019687478723439339293308912739004828366486863275870289691637209570901362108767803011594251571703173442202941619220689337241547830132925657543141441 : Int) * 28374882640929777782027747547961227013520355081601359288340724079998091038623142052148399639446417566474378421102574293679346660232095064034439384268800000000000 * 100000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G021082F04LogY * q11EdgeS005G021082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082F04LogY) * q11EdgeS005G021082F04LogP6) / ((1 : Rat) - (q11EdgeS005G021082F04LogY ^ 2))))) + ((q11EdgeS005G021082F04LogUp - q11EdgeS005G021082F04LogDown) / q11EdgeS005G021082F04LogDown)) + ((q11EdgeS005G021082F04LogK : Rat) * L2.hi)) = N3.frac (176715598522683229560019687478723439339293308912739004828366486863275870289691637209570901362108767803011594251571703173442202941619220689337241547830132925657543141441) (55419692658065972230522944429611771510781943518752654860040476718746271559810824320602343045793784309520270353715965417342473945765810671942264422400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (55419692658065972230522944429611771510781943518752654860040476718746271559810824320602343045793784309520270353715965417342473945765810671942264422400000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (3505989406730 : Int) * 55419692658065972230522944429611771510781943518752654860040476718746271559810824320602343045793784309520270353715965417342473945765810671942264422400000000000000000000 ≤ (176715598521177641688993155191791238809725282244711807333662698023750266427901982700237552980835853160609426436707029312268580052442393805690116743096453990058156038079 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (176715598521177641688993155191791238809725282244711807333662698023750266427901982700237552980835853160609426436707029312268580052442393805690116743096453990058156038079 : Int) * 1099511627776 < ((3505989406730 : Int)+1) * 55419692658065972230522944429611771510781943518752654860040476718746271559810824320602343045793784309520270353715965417342473945765810671942264422400000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G021082F04LogY * q11EdgeS005G021082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082F04LogY) * q11EdgeS005G021082F04LogP6) / ((1 : Rat) - (q11EdgeS005G021082F04LogY ^ 2))))) + ((q11EdgeS005G021082F04LogK : Rat) * L2.lo))) = N3.frac (3505989406730) 1099511627776 := root129_rdn_cert (3505989406730 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (55419692658065972230522944429611771510781943518752654860040476718746271559810824320602343045793784309520270353715965417342473945765810671942264422400000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((3505989406761 : Int)-1) * 55419692658065972230522944429611771510781943518752654860040476718746271559810824320602343045793784309520270353715965417342473945765810671942264422400000000000000000000 < (176715598522683229560019687478723439339293308912739004828366486863275870289691637209570901362108767803011594251571703173442202941619220689337241547830132925657543141441 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (176715598522683229560019687478723439339293308912739004828366486863275870289691637209570901362108767803011594251571703173442202941619220689337241547830132925657543141441 : Int) * 1099511627776 ≤ (3505989406761 : Int) * 55419692658065972230522944429611771510781943518752654860040476718746271559810824320602343045793784309520270353715965417342473945765810671942264422400000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G021082F04LogY * q11EdgeS005G021082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082F04LogY) * q11EdgeS005G021082F04LogP6) / ((1 : Rat) - (q11EdgeS005G021082F04LogY ^ 2))))) + ((q11EdgeS005G021082F04LogUp - q11EdgeS005G021082F04LogDown) / q11EdgeS005G021082F04LogDown)) + ((q11EdgeS005G021082F04LogK : Rat) * L2.hi))) = N3.frac (3505989406761) 1099511627776 := root129_rup_cert (3505989406761 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G021082F04LogPositive.lo = N3.frac (1752994703365) (549755813888) := by simp only [q11EdgeS005G021082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G021082F04LogPositive.hi = N3.frac (3505989406761) (1099511627776) := by simp only [q11EdgeS005G021082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (3505989406730 : Int) * 549755813888 = (1752994703365 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G021082F04LogY * q11EdgeS005G021082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082F04LogY) * q11EdgeS005G021082F04LogP6) / ((1 : Rat) - (q11EdgeS005G021082F04LogY ^ 2))))) + ((q11EdgeS005G021082F04LogK : Rat) * L2.lo))) = q11EdgeS005G021082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (3505989406761 : Int) * 1099511627776 = (3505989406761 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G021082F04LogY * q11EdgeS005G021082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082F04LogY) * q11EdgeS005G021082F04LogP6) / ((1 : Rat) - (q11EdgeS005G021082F04LogY ^ 2))))) + ((q11EdgeS005G021082F04LogUp - q11EdgeS005G021082F04LogDown) / q11EdgeS005G021082F04LogDown)) + ((q11EdgeS005G021082F04LogK : Rat) * L2.hi))) = q11EdgeS005G021082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G021082F04LogValue : QI := ⟨((1752994703365 : Rat) / 549755813888), ((3505989406761 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G021082F04LogValue_exact : logI q11EdgeS005G021082F04LogArgument = q11EdgeS005G021082F04LogValue := by
  refine q11LogI082_exact q11EdgeS005G021082F04LogArgument q11EdgeS005G021082F04LogK q11EdgeS005G021082F04LogPositive q11EdgeS005G021082F04LogValue q11EdgeS005G021082F04LogK_exact q11EdgeS005G021082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082F04LogArgument = N3.frac (16384258334045383368564379205383764081459038921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (675462408030653980970098047889188498025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 675462408030653980970098047889188498025000000 < (16384258334045383368564379205383764081459038921 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G021082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082F04LogPositive.lo = N3.frac (1752994703365) (549755813888) := by simp only [q11EdgeS005G021082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G021082F04LogPositive.hi = N3.frac (3505989406761) (1099511627776) := by simp only [q11EdgeS005G021082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G021082F04LogValue.lo = N3.frac (1752994703365) (549755813888) := by simp only [q11EdgeS005G021082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G021082F04LogValue.hi = N3.frac (3505989406761) (1099511627776) := by simp only [q11EdgeS005G021082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1752994703365 : Int) * 549755813888 = (1752994703365 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G021082F04LogPositive.lo = q11EdgeS005G021082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3505989406761 : Int) * 1099511627776 = (3505989406761 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G021082F04LogPositive.hi = q11EdgeS005G021082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G021082F04AtanMagnitude : Rat := ((125832821487645759741661 : Rat) / 23459739352850000000000)
def q11EdgeS005G021082F04AtanReduced : Rat := ((23459739352850000000000 : Rat) / 125832821487645759741661)
def q11EdgeS005G021082F04AtanRatio : Rat := ((-31993864076245759741661 : Rat) / 526791025303433038966644)
def q11EdgeS005G021082F04AtanDown : Rat := ((-66777192245 : Rat) / 1099511627776)
def q11EdgeS005G021082F04AtanUp : Rat := ((-16694298061 : Rat) / 274877906944)
def q11EdgeS005G021082F04AtanIndex : Nat := 1
theorem q11EdgeS005G021082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G021082F04AtanArgument = q11EdgeS005G021082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G021082F04AtanArgument = N3.frac (125832821487645759741661) (23459739352850000000000) := by simp only [q11EdgeS005G021082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 23459739352850000000000 ≤ (125832821487645759741661 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G021082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G021082F04AtanMagnitude = N3.frac (125832821487645759741661) (23459739352850000000000) := by simp only [q11EdgeS005G021082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (125832821487645759741661 : Int) * 23459739352850000000000 = (125832821487645759741661 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G021082F04AtanArgument = q11EdgeS005G021082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G021082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G021082F04AtanMagnitude = q11EdgeS005G021082F04AtanReduced := by
  have hBridge1 : q11EdgeS005G021082F04AtanMagnitude = N3.frac (125832821487645759741661) (23459739352850000000000) := by simp only [q11EdgeS005G021082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 23459739352850000000000 < (125832821487645759741661 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G021082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (125832821487645759741661 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (125832821487645759741661 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 23459739352850000000000 * (125832821487645759741661 : Int) = (23459739352850000000000 : Int) * 1 * (125832821487645759741661 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G021082F04AtanMagnitude) = N3.frac (23459739352850000000000) (125832821487645759741661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G021082F04AtanReduced = N3.frac (23459739352850000000000) (125832821487645759741661) := by simp only [q11EdgeS005G021082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (125832821487645759741661 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (125832821487645759741661 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (23459739352850000000000 : Int) * 125832821487645759741661 = (23459739352850000000000 : Int) * 125832821487645759741661 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G021082F04AtanMagnitude) = q11EdgeS005G021082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G021082F04AtanIndex_exact : atIdx q11EdgeS005G021082F04AtanReduced = q11EdgeS005G021082F04AtanIndex := by
  have hBridge1 : q11EdgeS005G021082F04AtanReduced = N3.frac (23459739352850000000000) (125832821487645759741661) := by simp only [q11EdgeS005G021082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (125832821487645759741661 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 125832821487645759741661 ≤ (23459739352850000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G021082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (125832821487645759741661 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (23459739352850000000000 : Int) * 8 < (3 : Int) * 125832821487645759741661 := by decide +kernel
  have hBridge25 : q11EdgeS005G021082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G021082F04AtanIndex]
theorem q11EdgeS005G021082F04AtanRatio_exact : (q11EdgeS005G021082F04AtanReduced - (q11EdgeS005G021082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G021082F04AtanReduced * ((q11EdgeS005G021082F04AtanIndex : Rat) / 4)) = q11EdgeS005G021082F04AtanRatio := by
  have hBridge1 : q11EdgeS005G021082F04AtanReduced = N3.frac (23459739352850000000000) (125832821487645759741661) := by simp only [q11EdgeS005G021082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G021082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G021082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G021082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G021082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (125832821487645759741661 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (503331285950583038966644 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((23459739352850000000000 : Int) * 4 - (1 : Int) * 125832821487645759741661) * (503331285950583038966644 : Int) = (-31993864076245759741661 : Int) * 125832821487645759741661 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G021082F04AtanReduced - ((q11EdgeS005G021082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-31993864076245759741661) (503331285950583038966644) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (125832821487645759741661 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (125832821487645759741661 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (23459739352850000000000 : Int) * (1 : Int) * (125832821487645759741661 : Int) = (5864934838212500000000 : Int) * 125832821487645759741661 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082F04AtanReduced * ((q11EdgeS005G021082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (5864934838212500000000) (125832821487645759741661) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (125832821487645759741661 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (125832821487645759741661 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 125832821487645759741661 + (5864934838212500000000 : Int) * 1) * (125832821487645759741661 : Int) = (131697756325858259741661 : Int) * 1 * 125832821487645759741661 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G021082F04AtanReduced * ((q11EdgeS005G021082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (131697756325858259741661) (125832821487645759741661) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (503331285950583038966644 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (125832821487645759741661 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (526791025303433038966644 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (131697756325858259741661 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-31993864076245759741661 : Int) * 125832821487645759741661 * (526791025303433038966644 : Int) = (-31993864076245759741661 : Int) * 503331285950583038966644 * (131697756325858259741661 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G021082F04AtanReduced - ((q11EdgeS005G021082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G021082F04AtanReduced * ((q11EdgeS005G021082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-31993864076245759741661) (526791025303433038966644) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G021082F04AtanRatio = N3.frac (-31993864076245759741661) (526791025303433038966644) := by simp only [q11EdgeS005G021082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (526791025303433038966644 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (526791025303433038966644 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-31993864076245759741661 : Int) * 526791025303433038966644 = (-31993864076245759741661 : Int) * 526791025303433038966644 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G021082F04AtanReduced - ((q11EdgeS005G021082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G021082F04AtanReduced * ((q11EdgeS005G021082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G021082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G021082F04AtanDown_exact : rdn q11EdgeS005G021082F04AtanRatio = q11EdgeS005G021082F04AtanDown := by
  have hBridge1 : q11EdgeS005G021082F04AtanRatio = N3.frac (-31993864076245759741661) (526791025303433038966644) := by simp only [q11EdgeS005G021082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (526791025303433038966644 : Nat) := by decide +kernel
  have hInt3 : (-66777192245 : Int) * 526791025303433038966644 ≤ (-31993864076245759741661 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-31993864076245759741661 : Int) * 1099511627776 < ((-66777192245 : Int)+1) * 526791025303433038966644 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G021082F04AtanRatio) = N3.frac (-66777192245) 1099511627776 := root129_rdn_cert (-66777192245 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G021082F04AtanDown = N3.frac (-66777192245) (1099511627776) := by simp only [q11EdgeS005G021082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-66777192245 : Int) * 1099511627776 = (-66777192245 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G021082F04AtanRatio) = q11EdgeS005G021082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G021082F04AtanUp_exact : rup q11EdgeS005G021082F04AtanRatio = q11EdgeS005G021082F04AtanUp := by
  have hBridge1 : q11EdgeS005G021082F04AtanRatio = N3.frac (-31993864076245759741661) (526791025303433038966644) := by simp only [q11EdgeS005G021082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (526791025303433038966644 : Nat) := by decide +kernel
  have hInt3 : ((-66777192244 : Int)-1) * 526791025303433038966644 < (-31993864076245759741661 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-31993864076245759741661 : Int) * 1099511627776 ≤ (-66777192244 : Int) * 526791025303433038966644 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G021082F04AtanRatio) = N3.frac (-66777192244) 1099511627776 := root129_rup_cert (-66777192244 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G021082F04AtanUp = N3.frac (-16694298061) (274877906944) := by simp only [q11EdgeS005G021082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-66777192244 : Int) * 274877906944 = (-16694298061 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G021082F04AtanRatio) = q11EdgeS005G021082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G021082F04AtanH0 : Rat := ((1787303798095656356520764156278497386741385708182329542345576504729032501253618554419335151504666995379337783993166627904793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS005G021082F04AtanH1 : Rat := ((492323884525869925118836682264380555989639769150331038280337811250901749411447617830557507915770591 : Rat) / (693 * 2 ^ 320))
def q11EdgeS005G021082F04AtanH2 : Rat := ((1221208269249590093832478435945955884216882303625427971389460600336070554893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G021082F04AtanH3 : Rat := ((144274820592176243696443001968553413900536100125199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G021082F04AtanH4 : Rat := ((13258051275123789728507711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G021082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G021082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G021082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G021082F04AtanP1 : Rat := ((4459193404125688140025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G021082F04AtanP2 : Rat := ((19884405815398042665936814298742944007000625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G021082F04AtanP3 : Rat := ((88668411256981427472895691289434612020941342151710129135262515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G021082F04AtanP4 : Rat := ((395389594631435498027502623292904772352086373112582598804626410987410644729008750390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G021082F04AtanP5 : Rat := ((1763118672440426766590158561523254081890038562238291054659437053327188955976982054827032603436047148447265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G021082F04AtanP6 : Rat := ((7862087154837190727106267096768564635647823146376878930632821178044537499400465872349538627318981481204965906962479383203369140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G021082F04AtanH6_exact : hsum (-q11EdgeS005G021082F04AtanDown ^ 2) 6 0 = q11EdgeS005G021082F04AtanH6 := by
  have hBridge1 : q11EdgeS005G021082F04AtanDown = N3.frac (-66777192245) (1099511627776) := by simp only [q11EdgeS005G021082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66777192245 : Int) * (-66777192245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4459193404125688140025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082F04AtanDown * q11EdgeS005G021082F04AtanDown) = N3.frac (4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F04AtanDown ^ 2) = (q11EdgeS005G021082F04AtanDown * q11EdgeS005G021082F04AtanDown) := pow_two q11EdgeS005G021082F04AtanDown
  have hBridge8 : (q11EdgeS005G021082F04AtanDown ^ 2) = N3.frac (4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082F04AtanDown ^ 2)) = N3.frac (-4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G021082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G021082F04AtanH5_exact : hsum (-q11EdgeS005G021082F04AtanDown ^ 2) 5 1 = q11EdgeS005G021082F04AtanH5 := by
  have hBridge1 : q11EdgeS005G021082F04AtanDown = N3.frac (-66777192245) (1099511627776) := by simp only [q11EdgeS005G021082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66777192245 : Int) * (-66777192245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4459193404125688140025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082F04AtanDown * q11EdgeS005G021082F04AtanDown) = N3.frac (4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F04AtanDown ^ 2) = (q11EdgeS005G021082F04AtanDown * q11EdgeS005G021082F04AtanDown) := pow_two q11EdgeS005G021082F04AtanDown
  have hBridge8 : (q11EdgeS005G021082F04AtanDown ^ 2) = N3.frac (4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082F04AtanDown ^ 2)) = N3.frac (-4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-4459193404125688140025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G021082F04AtanDown ^ 2)) * q11EdgeS005G021082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G021082F04AtanDown ^ 2)) * q11EdgeS005G021082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G021082F04AtanDown ^ 2)) * q11EdgeS005G021082F04AtanH6)) = q11EdgeS005G021082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082F04AtanDown ^ 2) 5 0 q11EdgeS005G021082F04AtanH6 q11EdgeS005G021082F04AtanH5 q11EdgeS005G021082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e67c20fca94867d4 : q11EdgeS005G021082F04AtanH4 = N3.frac (13258051275123789728507711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G021082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F04AtanH4_exact : hsum (-q11EdgeS005G021082F04AtanDown ^ 2) 4 2 = q11EdgeS005G021082F04AtanH4 := by
  have hBridge1 : q11EdgeS005G021082F04AtanDown = N3.frac (-66777192245) (1099511627776) := by simp only [q11EdgeS005G021082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66777192245 : Int) * (-66777192245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4459193404125688140025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082F04AtanDown * q11EdgeS005G021082F04AtanDown) = N3.frac (4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F04AtanDown ^ 2) = (q11EdgeS005G021082F04AtanDown * q11EdgeS005G021082F04AtanDown) := pow_two q11EdgeS005G021082F04AtanDown
  have hBridge8 : (q11EdgeS005G021082F04AtanDown ^ 2) = N3.frac (4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082F04AtanDown ^ 2)) = N3.frac (-4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082F04AtanH4 = N3.frac (13258051275123789728507711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e67c20fca94867d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4459193404125688140025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4459193404125688140025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G021082F04AtanDown ^ 2)) * q11EdgeS005G021082F04AtanH5) = N3.frac (-4459193404125688140025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4459193404125688140025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13258051275123789728507711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G021082F04AtanDown ^ 2)) * q11EdgeS005G021082F04AtanH5)) = N3.frac (13258051275123789728507711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13258051275123789728507711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13258051275123789728507711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G021082F04AtanDown ^ 2)) * q11EdgeS005G021082F04AtanH5)) = q11EdgeS005G021082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082F04AtanDown ^ 2) 4 1 q11EdgeS005G021082F04AtanH5 q11EdgeS005G021082F04AtanH4 q11EdgeS005G021082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_09110a3d3aa84f7c : q11EdgeS005G021082F04AtanH3 = N3.frac (144274820592176243696443001968553413900536100125199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G021082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F04AtanH3_exact : hsum (-q11EdgeS005G021082F04AtanDown ^ 2) 3 3 = q11EdgeS005G021082F04AtanH3 := by
  have hBridge1 : q11EdgeS005G021082F04AtanDown = N3.frac (-66777192245) (1099511627776) := by simp only [q11EdgeS005G021082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66777192245 : Int) * (-66777192245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4459193404125688140025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082F04AtanDown * q11EdgeS005G021082F04AtanDown) = N3.frac (4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F04AtanDown ^ 2) = (q11EdgeS005G021082F04AtanDown * q11EdgeS005G021082F04AtanDown) := pow_two q11EdgeS005G021082F04AtanDown
  have hBridge8 : (q11EdgeS005G021082F04AtanDown ^ 2) = N3.frac (4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082F04AtanDown ^ 2)) = N3.frac (-4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082F04AtanH3 = N3.frac (144274820592176243696443001968553413900536100125199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_09110a3d3aa84f7c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082F04AtanH4 = N3.frac (13258051275123789728507711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e67c20fca94867d4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4459193404125688140025 : Int) * (13258051275123789728507711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-59120214797592172245970924336943577914460232775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082F04AtanDown ^ 2)) * q11EdgeS005G021082F04AtanH4) = N3.frac (-59120214797592172245970924336943577914460232775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-59120214797592172245970924336943577914460232775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144274820592176243696443001968553413900536100125199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G021082F04AtanDown ^ 2)) * q11EdgeS005G021082F04AtanH4)) = N3.frac (144274820592176243696443001968553413900536100125199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144274820592176243696443001968553413900536100125199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144274820592176243696443001968553413900536100125199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G021082F04AtanDown ^ 2)) * q11EdgeS005G021082F04AtanH4)) = q11EdgeS005G021082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082F04AtanDown ^ 2) 3 2 q11EdgeS005G021082F04AtanH4 q11EdgeS005G021082F04AtanH3 q11EdgeS005G021082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0ca00bdee478bdd1 : q11EdgeS005G021082F04AtanH2 = N3.frac (1221208269249590093832478435945955884216882303625427971389460600336070554893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G021082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F04AtanH2_exact : hsum (-q11EdgeS005G021082F04AtanDown ^ 2) 2 4 = q11EdgeS005G021082F04AtanH2 := by
  have hBridge1 : q11EdgeS005G021082F04AtanDown = N3.frac (-66777192245) (1099511627776) := by simp only [q11EdgeS005G021082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66777192245 : Int) * (-66777192245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4459193404125688140025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082F04AtanDown * q11EdgeS005G021082F04AtanDown) = N3.frac (4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F04AtanDown ^ 2) = (q11EdgeS005G021082F04AtanDown * q11EdgeS005G021082F04AtanDown) := pow_two q11EdgeS005G021082F04AtanDown
  have hBridge8 : (q11EdgeS005G021082F04AtanDown ^ 2) = N3.frac (4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082F04AtanDown ^ 2)) = N3.frac (-4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082F04AtanH2 = N3.frac (1221208269249590093832478435945955884216882303625427971389460600336070554893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0ca00bdee478bdd1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082F04AtanH3 = N3.frac (144274820592176243696443001968553413900536100125199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_09110a3d3aa84f7c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4459193404125688140025 : Int) * (144274820592176243696443001968553413900536100125199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-643349328366049313749346413777329450312807381875193317762499431942989975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082F04AtanDown ^ 2)) * q11EdgeS005G021082F04AtanH3) = N3.frac (-643349328366049313749346413777329450312807381875193317762499431942989975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-643349328366049313749346413777329450312807381875193317762499431942989975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221208269249590093832478435945955884216882303625427971389460600336070554893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G021082F04AtanDown ^ 2)) * q11EdgeS005G021082F04AtanH3)) = N3.frac (1221208269249590093832478435945955884216882303625427971389460600336070554893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221208269249590093832478435945955884216882303625427971389460600336070554893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221208269249590093832478435945955884216882303625427971389460600336070554893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G021082F04AtanDown ^ 2)) * q11EdgeS005G021082F04AtanH3)) = q11EdgeS005G021082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082F04AtanDown ^ 2) 2 3 q11EdgeS005G021082F04AtanH3 q11EdgeS005G021082F04AtanH2 q11EdgeS005G021082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7af3b993c5b81591 : q11EdgeS005G021082F04AtanH1 = N3.frac (492323884525869925118836682264380555989639769150331038280337811250901749411447617830557507915770591) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G021082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F04AtanH1_exact : hsum (-q11EdgeS005G021082F04AtanDown ^ 2) 1 5 = q11EdgeS005G021082F04AtanH1 := by
  have hBridge1 : q11EdgeS005G021082F04AtanDown = N3.frac (-66777192245) (1099511627776) := by simp only [q11EdgeS005G021082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66777192245 : Int) * (-66777192245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4459193404125688140025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082F04AtanDown * q11EdgeS005G021082F04AtanDown) = N3.frac (4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F04AtanDown ^ 2) = (q11EdgeS005G021082F04AtanDown * q11EdgeS005G021082F04AtanDown) := pow_two q11EdgeS005G021082F04AtanDown
  have hBridge8 : (q11EdgeS005G021082F04AtanDown ^ 2) = N3.frac (4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082F04AtanDown ^ 2)) = N3.frac (-4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082F04AtanH1 = N3.frac (492323884525869925118836682264380555989639769150331038280337811250901749411447617830557507915770591) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7af3b993c5b81591
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082F04AtanH2 = N3.frac (1221208269249590093832478435945955884216882303625427971389460600336070554893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0ca00bdee478bdd1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4459193404125688140025 : Int) * (1221208269249590093832478435945955884216882303625427971389460600336070554893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1089120771860303914413331860785982483584975514055751577428800156031007243880349224746734166578465 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082F04AtanDown ^ 2)) * q11EdgeS005G021082F04AtanH2) = N3.frac (-1089120771860303914413331860785982483584975514055751577428800156031007243880349224746734166578465) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1089120771860303914413331860785982483584975514055751577428800156031007243880349224746734166578465 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492323884525869925118836682264380555989639769150331038280337811250901749411447617830557507915770591 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G021082F04AtanDown ^ 2)) * q11EdgeS005G021082F04AtanH2)) = N3.frac (492323884525869925118836682264380555989639769150331038280337811250901749411447617830557507915770591) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492323884525869925118836682264380555989639769150331038280337811250901749411447617830557507915770591 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492323884525869925118836682264380555989639769150331038280337811250901749411447617830557507915770591 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G021082F04AtanDown ^ 2)) * q11EdgeS005G021082F04AtanH2)) = q11EdgeS005G021082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082F04AtanDown ^ 2) 1 4 q11EdgeS005G021082F04AtanH2 q11EdgeS005G021082F04AtanH1 q11EdgeS005G021082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7c37f731e586be8f : q11EdgeS005G021082F04AtanH0 = N3.frac (1787303798095656356520764156278497386741385708182329542345576504729032501253618554419335151504666995379337783993166627904793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G021082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F04AtanH0_exact : hsum (-q11EdgeS005G021082F04AtanDown ^ 2) 0 6 = q11EdgeS005G021082F04AtanH0 := by
  have hBridge1 : q11EdgeS005G021082F04AtanDown = N3.frac (-66777192245) (1099511627776) := by simp only [q11EdgeS005G021082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-66777192245 : Int) * (-66777192245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4459193404125688140025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082F04AtanDown * q11EdgeS005G021082F04AtanDown) = N3.frac (4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F04AtanDown ^ 2) = (q11EdgeS005G021082F04AtanDown * q11EdgeS005G021082F04AtanDown) := pow_two q11EdgeS005G021082F04AtanDown
  have hBridge8 : (q11EdgeS005G021082F04AtanDown ^ 2) = N3.frac (4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082F04AtanDown ^ 2)) = N3.frac (-4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082F04AtanH0 = N3.frac (1787303798095656356520764156278497386741385708182329542345576504729032501253618554419335151504666995379337783993166627904793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7c37f731e586be8f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082F04AtanH1 = N3.frac (492323884525869925118836682264380555989639769150331038280337811250901749411447617830557507915770591) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7af3b993c5b81591
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4459193404125688140025 : Int) * (492323884525869925118836682264380555989639769150331038280337811250901749411447617830557507915770591 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-2195367418571296110787829919589842169100406248322352046070429353636300804052393459009078318468521805743114183947385004775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082F04AtanDown ^ 2)) * q11EdgeS005G021082F04AtanH1) = N3.frac (-2195367418571296110787829919589842169100406248322352046070429353636300804052393459009078318468521805743114183947385004775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-2195367418571296110787829919589842169100406248322352046070429353636300804052393459009078318468521805743114183947385004775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1787303798095656356520764156278497386741385708182329542345576504729032501253618554419335151504666995379337783993166627904793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G021082F04AtanDown ^ 2)) * q11EdgeS005G021082F04AtanH1)) = N3.frac (1787303798095656356520764156278497386741385708182329542345576504729032501253618554419335151504666995379337783993166627904793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1787303798095656356520764156278497386741385708182329542345576504729032501253618554419335151504666995379337783993166627904793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1787303798095656356520764156278497386741385708182329542345576504729032501253618554419335151504666995379337783993166627904793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G021082F04AtanDown ^ 2)) * q11EdgeS005G021082F04AtanH1)) = q11EdgeS005G021082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082F04AtanDown ^ 2) 0 5 q11EdgeS005G021082F04AtanH1 q11EdgeS005G021082F04AtanH0 q11EdgeS005G021082F04AtanH1_exact hBridge33
theorem q11EdgeS005G021082F04AtanP0_exact : (q11EdgeS005G021082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G021082F04AtanP0 := by
  have hBridge1 : q11EdgeS005G021082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G021082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ce9d61b08632f3b8 : q11EdgeS005G021082F04AtanP1 = N3.frac (4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G021082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F04AtanP1_exact : (q11EdgeS005G021082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G021082F04AtanP1 := by
  have hBridge1 : q11EdgeS005G021082F04AtanP1 = N3.frac (4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ce9d61b08632f3b8
  have hBridge2 : q11EdgeS005G021082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082F04AtanDown = N3.frac (-66777192245) (1099511627776) := by simp only [q11EdgeS005G021082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-66777192245 : Int) * (-66777192245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4459193404125688140025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082F04AtanDown * q11EdgeS005G021082F04AtanDown) = N3.frac (4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F04AtanDown ^ 2) = (q11EdgeS005G021082F04AtanDown * q11EdgeS005G021082F04AtanDown) := pow_two q11EdgeS005G021082F04AtanDown
  have hBridge10 : (q11EdgeS005G021082F04AtanDown ^ 2) = N3.frac (4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4459193404125688140025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4459193404125688140025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082F04AtanP0 * (q11EdgeS005G021082F04AtanDown ^ 2)) = N3.frac (4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4459193404125688140025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4459193404125688140025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082F04AtanP0 * (q11EdgeS005G021082F04AtanDown ^ 2)) = q11EdgeS005G021082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F04AtanDown ^ 2) 0 q11EdgeS005G021082F04AtanP0 q11EdgeS005G021082F04AtanP1 q11EdgeS005G021082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_031f0537a4ea1d9e : q11EdgeS005G021082F04AtanP2 = N3.frac (19884405815398042665936814298742944007000625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G021082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F04AtanP2_exact : (q11EdgeS005G021082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G021082F04AtanP2 := by
  have hBridge1 : q11EdgeS005G021082F04AtanP2 = N3.frac (19884405815398042665936814298742944007000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_031f0537a4ea1d9e
  have hBridge2 : q11EdgeS005G021082F04AtanP1 = N3.frac (4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ce9d61b08632f3b8
  have hBridge3 : q11EdgeS005G021082F04AtanDown = N3.frac (-66777192245) (1099511627776) := by simp only [q11EdgeS005G021082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-66777192245 : Int) * (-66777192245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4459193404125688140025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082F04AtanDown * q11EdgeS005G021082F04AtanDown) = N3.frac (4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F04AtanDown ^ 2) = (q11EdgeS005G021082F04AtanDown * q11EdgeS005G021082F04AtanDown) := pow_two q11EdgeS005G021082F04AtanDown
  have hBridge10 : (q11EdgeS005G021082F04AtanDown ^ 2) = N3.frac (4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4459193404125688140025 : Int) * (4459193404125688140025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (19884405815398042665936814298742944007000625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082F04AtanP1 * (q11EdgeS005G021082F04AtanDown ^ 2)) = N3.frac (19884405815398042665936814298742944007000625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19884405815398042665936814298742944007000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (19884405815398042665936814298742944007000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082F04AtanP1 * (q11EdgeS005G021082F04AtanDown ^ 2)) = q11EdgeS005G021082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F04AtanDown ^ 2) 1 q11EdgeS005G021082F04AtanP1 q11EdgeS005G021082F04AtanP2 q11EdgeS005G021082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_280c3c7e621e358e : q11EdgeS005G021082F04AtanP3 = N3.frac (88668411256981427472895691289434612020941342151710129135262515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G021082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F04AtanP3_exact : (q11EdgeS005G021082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G021082F04AtanP3 := by
  have hBridge1 : q11EdgeS005G021082F04AtanP3 = N3.frac (88668411256981427472895691289434612020941342151710129135262515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_280c3c7e621e358e
  have hBridge2 : q11EdgeS005G021082F04AtanP2 = N3.frac (19884405815398042665936814298742944007000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_031f0537a4ea1d9e
  have hBridge3 : q11EdgeS005G021082F04AtanDown = N3.frac (-66777192245) (1099511627776) := by simp only [q11EdgeS005G021082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-66777192245 : Int) * (-66777192245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4459193404125688140025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082F04AtanDown * q11EdgeS005G021082F04AtanDown) = N3.frac (4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F04AtanDown ^ 2) = (q11EdgeS005G021082F04AtanDown * q11EdgeS005G021082F04AtanDown) := pow_two q11EdgeS005G021082F04AtanDown
  have hBridge10 : (q11EdgeS005G021082F04AtanDown ^ 2) = N3.frac (4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19884405815398042665936814298742944007000625 : Int) * (4459193404125688140025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (88668411256981427472895691289434612020941342151710129135262515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082F04AtanP2 * (q11EdgeS005G021082F04AtanDown ^ 2)) = N3.frac (88668411256981427472895691289434612020941342151710129135262515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (88668411256981427472895691289434612020941342151710129135262515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (88668411256981427472895691289434612020941342151710129135262515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082F04AtanP2 * (q11EdgeS005G021082F04AtanDown ^ 2)) = q11EdgeS005G021082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F04AtanDown ^ 2) 2 q11EdgeS005G021082F04AtanP2 q11EdgeS005G021082F04AtanP3 q11EdgeS005G021082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7676a249f2af78dc : q11EdgeS005G021082F04AtanP4 = N3.frac (395389594631435498027502623292904772352086373112582598804626410987410644729008750390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G021082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F04AtanP4_exact : (q11EdgeS005G021082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G021082F04AtanP4 := by
  have hBridge1 : q11EdgeS005G021082F04AtanP4 = N3.frac (395389594631435498027502623292904772352086373112582598804626410987410644729008750390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7676a249f2af78dc
  have hBridge2 : q11EdgeS005G021082F04AtanP3 = N3.frac (88668411256981427472895691289434612020941342151710129135262515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_280c3c7e621e358e
  have hBridge3 : q11EdgeS005G021082F04AtanDown = N3.frac (-66777192245) (1099511627776) := by simp only [q11EdgeS005G021082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-66777192245 : Int) * (-66777192245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4459193404125688140025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082F04AtanDown * q11EdgeS005G021082F04AtanDown) = N3.frac (4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F04AtanDown ^ 2) = (q11EdgeS005G021082F04AtanDown * q11EdgeS005G021082F04AtanDown) := pow_two q11EdgeS005G021082F04AtanDown
  have hBridge10 : (q11EdgeS005G021082F04AtanDown ^ 2) = N3.frac (4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (88668411256981427472895691289434612020941342151710129135262515625 : Int) * (4459193404125688140025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (395389594631435498027502623292904772352086373112582598804626410987410644729008750390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082F04AtanP3 * (q11EdgeS005G021082F04AtanDown ^ 2)) = N3.frac (395389594631435498027502623292904772352086373112582598804626410987410644729008750390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (395389594631435498027502623292904772352086373112582598804626410987410644729008750390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (395389594631435498027502623292904772352086373112582598804626410987410644729008750390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082F04AtanP3 * (q11EdgeS005G021082F04AtanDown ^ 2)) = q11EdgeS005G021082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F04AtanDown ^ 2) 3 q11EdgeS005G021082F04AtanP3 q11EdgeS005G021082F04AtanP4 q11EdgeS005G021082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2435f55815647ff3 : q11EdgeS005G021082F04AtanP5 = N3.frac (1763118672440426766590158561523254081890038562238291054659437053327188955976982054827032603436047148447265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G021082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F04AtanP5_exact : (q11EdgeS005G021082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G021082F04AtanP5 := by
  have hBridge1 : q11EdgeS005G021082F04AtanP5 = N3.frac (1763118672440426766590158561523254081890038562238291054659437053327188955976982054827032603436047148447265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2435f55815647ff3
  have hBridge2 : q11EdgeS005G021082F04AtanP4 = N3.frac (395389594631435498027502623292904772352086373112582598804626410987410644729008750390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7676a249f2af78dc
  have hBridge3 : q11EdgeS005G021082F04AtanDown = N3.frac (-66777192245) (1099511627776) := by simp only [q11EdgeS005G021082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-66777192245 : Int) * (-66777192245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4459193404125688140025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082F04AtanDown * q11EdgeS005G021082F04AtanDown) = N3.frac (4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F04AtanDown ^ 2) = (q11EdgeS005G021082F04AtanDown * q11EdgeS005G021082F04AtanDown) := pow_two q11EdgeS005G021082F04AtanDown
  have hBridge10 : (q11EdgeS005G021082F04AtanDown ^ 2) = N3.frac (4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (395389594631435498027502623292904772352086373112582598804626410987410644729008750390625 : Int) * (4459193404125688140025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1763118672440426766590158561523254081890038562238291054659437053327188955976982054827032603436047148447265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082F04AtanP4 * (q11EdgeS005G021082F04AtanDown ^ 2)) = N3.frac (1763118672440426766590158561523254081890038562238291054659437053327188955976982054827032603436047148447265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1763118672440426766590158561523254081890038562238291054659437053327188955976982054827032603436047148447265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1763118672440426766590158561523254081890038562238291054659437053327188955976982054827032603436047148447265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082F04AtanP4 * (q11EdgeS005G021082F04AtanDown ^ 2)) = q11EdgeS005G021082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F04AtanDown ^ 2) 4 q11EdgeS005G021082F04AtanP4 q11EdgeS005G021082F04AtanP5 q11EdgeS005G021082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6cb896af04385540 : q11EdgeS005G021082F04AtanP6 = N3.frac (7862087154837190727106267096768564635647823146376878930632821178044537499400465872349538627318981481204965906962479383203369140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G021082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F04AtanP6_exact : (q11EdgeS005G021082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G021082F04AtanP6 := by
  have hBridge1 : q11EdgeS005G021082F04AtanP6 = N3.frac (7862087154837190727106267096768564635647823146376878930632821178044537499400465872349538627318981481204965906962479383203369140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6cb896af04385540
  have hBridge2 : q11EdgeS005G021082F04AtanP5 = N3.frac (1763118672440426766590158561523254081890038562238291054659437053327188955976982054827032603436047148447265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2435f55815647ff3
  have hBridge3 : q11EdgeS005G021082F04AtanDown = N3.frac (-66777192245) (1099511627776) := by simp only [q11EdgeS005G021082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-66777192245 : Int) * (-66777192245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4459193404125688140025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082F04AtanDown * q11EdgeS005G021082F04AtanDown) = N3.frac (4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F04AtanDown ^ 2) = (q11EdgeS005G021082F04AtanDown * q11EdgeS005G021082F04AtanDown) := pow_two q11EdgeS005G021082F04AtanDown
  have hBridge10 : (q11EdgeS005G021082F04AtanDown ^ 2) = N3.frac (4459193404125688140025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1763118672440426766590158561523254081890038562238291054659437053327188955976982054827032603436047148447265625 : Int) * (4459193404125688140025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (7862087154837190727106267096768564635647823146376878930632821178044537499400465872349538627318981481204965906962479383203369140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082F04AtanP5 * (q11EdgeS005G021082F04AtanDown ^ 2)) = N3.frac (7862087154837190727106267096768564635647823146376878930632821178044537499400465872349538627318981481204965906962479383203369140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7862087154837190727106267096768564635647823146376878930632821178044537499400465872349538627318981481204965906962479383203369140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (7862087154837190727106267096768564635647823146376878930632821178044537499400465872349538627318981481204965906962479383203369140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082F04AtanP5 * (q11EdgeS005G021082F04AtanDown ^ 2)) = q11EdgeS005G021082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F04AtanDown ^ 2) 5 q11EdgeS005G021082F04AtanP5 q11EdgeS005G021082F04AtanP6 q11EdgeS005G021082F04AtanP5_exact hBridge19
def q11EdgeS005G021082F04AtanSeries : QI := ⟨((-1875726603945296049714817486729601207336159642022891604880840001931953142267037219080858499376948873483667924584768398791167808474306715681704372526273116237705 : Rat) / (9009 * 2 ^ 520)), ((-1875726603917171489363786648402765130339701781962214383168361299975570267712096077285220306272281260381944661019802581054551467793323718076528285554483416010871 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS005G021082F04AtanShifted : QI := ⟨((2717791303021226452936696808552504050330856870854476073316487822818643649705566903411288173903957379365862707714503938959448279143428838151131575628674736621013139887250940899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2717791303034637288399684613178469521559804417031196450860346849048203506591560795651545795499291001571260982788358796319528427435163938256051256682637037623010839348651285533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G021082F04AtanPositive : QI := ⟨((20443581675425859641573284014686928935369628396900730107027435477624413647593140856957060152200596349915415843209494298090700788024568157151052515295977906520474080383494726627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20443581675439270477109996759279235261865948008024250086477093824335978431200272179035262947225454254783172568937759331830211781659566228955277292010494911287515371607526792221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G021082F04AtanValue : QI := ⟨((1524447207131 : Rat) / 1099511627776), ((1524447207133 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e7aef912e6af2b1b : q11EdgeS005G021082F04AtanSeries.lo = N3.frac (-1875726603945296049714817486729601207336159642022891604880840001931953142267037219080858499376948873483667924584768398791167808474306715681704372526273116237705) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_171bf61ee1518dd1 : q11EdgeS005G021082F04AtanSeries.hi = N3.frac (-1875726603917171489363786648402765130339701781962214383168361299975570267712096077285220306272281260381944661019802581054551467793323718076528285554483416010871) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F04AtanSeries_exact : atser q11EdgeS005G021082F04AtanRatio = q11EdgeS005G021082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G021082F04AtanRatio q11EdgeS005G021082F04AtanDown q11EdgeS005G021082F04AtanUp q11EdgeS005G021082F04AtanH0 q11EdgeS005G021082F04AtanP6 q11EdgeS005G021082F04AtanSeries
    q11EdgeS005G021082F04AtanDown_exact q11EdgeS005G021082F04AtanUp_exact q11EdgeS005G021082F04AtanH0_exact q11EdgeS005G021082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082F04AtanDown = N3.frac (-66777192245) (1099511627776) := by simp only [q11EdgeS005G021082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G021082F04AtanUp = N3.frac (-16694298061) (274877906944) := by simp only [q11EdgeS005G021082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G021082F04AtanH0 = N3.frac (1787303798095656356520764156278497386741385708182329542345576504729032501253618554419335151504666995379337783993166627904793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7c37f731e586be8f
  have hBridge7 : q11EdgeS005G021082F04AtanP6 = N3.frac (7862087154837190727106267096768564635647823146376878930632821178044537499400465872349538627318981481204965906962479383203369140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6cb896af04385540
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-66777192245 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G021082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-66777192245 : Int) * (1787303798095656356520764156278497386741385708182329542345576504729032501253618554419335151504666995379337783993166627904793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-119351129325652309418843327398114443754159627532986889361153430481645754969066089710358937757113348965152565902503971677916743717930285 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G021082F04AtanDown * q11EdgeS005G021082F04AtanH0) = N3.frac (-119351129325652309418843327398114443754159627532986889361153430481645754969066089710358937757113348965152565902503971677916743717930285) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G021082F04AtanDown) = N3.frac (66777192245) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-66777192245) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (66777192245 : Int) * (7862087154837190727106267096768564635647823146376878930632821178044537499400465872349538627318981481204965906962479383203369140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (525008105385508166859706530465232458947363066361369619573957919312987453769576481800446770753533035308018862617904269774020405035216064453125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G021082F04AtanDown) * q11EdgeS005G021082F04AtanP6) = N3.frac (525008105385508166859706530465232458947363066361369619573957919312987453769576481800446770753533035308018862617904269774020405035216064453125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (525008105385508166859706530465232458947363066361369619573957919312987453769576481800446770753533035308018862617904269774020405035216064453125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (525008105385508166859706530465232458947363066361369619573957919312987453769576481800446770753533035308018862617904269774020405035216064453125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G021082F04AtanDown) * q11EdgeS005G021082F04AtanP6) / (13 : Rat)) = N3.frac (525008105385508166859706530465232458947363066361369619573957919312987453769576481800446770753533035308018862617904269774020405035216064453125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-119351129325652309418843327398114443754159627532986889361153430481645754969066089710358937757113348965152565902503971677916743717930285 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (525008105385508166859706530465232458947363066361369619573957919312987453769576481800446770753533035308018862617904269774020405035216064453125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-1875726603945296049714817486729601207336159642022891604880840001931953142267037219080858499376948873483667924584768398791167808474306715681704372526273116237705 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G021082F04AtanDown * q11EdgeS005G021082F04AtanH0) - (((-q11EdgeS005G021082F04AtanDown) * q11EdgeS005G021082F04AtanP6) / (13 : Rat))) = N3.frac (-1875726603945296049714817486729601207336159642022891604880840001931953142267037219080858499376948873483667924584768398791167808474306715681704372526273116237705) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-119351129325652309418843327398114443754159627532986889361153430481645754969066089710358937757113348965152565902503971677916743717930285 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (525008105385508166859706530465232458947363066361369619573957919312987453769576481800446770753533035308018862617904269774020405035216064453125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-1875726603945295322053583422415281939782908417210703503835630025073660412761361051280247574743945098064443660187981461877024220058988808889422993716807784206455 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G021082F04AtanDown * q11EdgeS005G021082F04AtanH0) + (((-q11EdgeS005G021082F04AtanDown) * q11EdgeS005G021082F04AtanP6) / (13 : Rat))) = N3.frac (-1875726603945295322053583422415281939782908417210703503835630025073660412761361051280247574743945098064443660187981461877024220058988808889422993716807784206455) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-16694298061 : Int) * 1099511627776 - (-66777192245 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G021082F04AtanUp - q11EdgeS005G021082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-1875726603945295322053583422415281939782908417210703503835630025073660412761361051280247574743945098064443660187981461877024220058988808889422993716807784206455 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-1875726603917171489363786648402765130339701781962214383168361299975570267712096077285220306272281260381944661019802581054551467793323718076528285554483416010871 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G021082F04AtanDown * q11EdgeS005G021082F04AtanH0) + (((-q11EdgeS005G021082F04AtanDown) * q11EdgeS005G021082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G021082F04AtanUp - q11EdgeS005G021082F04AtanDown)) = N3.frac (-1875726603917171489363786648402765130339701781962214383168361299975570267712096077285220306272281260381944661019802581054551467793323718076528285554483416010871) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G021082F04AtanSeries.lo = N3.frac (-1875726603945296049714817486729601207336159642022891604880840001931953142267037219080858499376948873483667924584768398791167808474306715681704372526273116237705) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7aef912e6af2b1b
  have hBridge53 : q11EdgeS005G021082F04AtanSeries.hi = N3.frac (-1875726603917171489363786648402765130339701781962214383168361299975570267712096077285220306272281260381944661019802581054551467793323718076528285554483416010871) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_171bf61ee1518dd1
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-1875726603945296049714817486729601207336159642022891604880840001931953142267037219080858499376948873483667924584768398791167808474306715681704372526273116237705 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-1875726603945296049714817486729601207336159642022891604880840001931953142267037219080858499376948873483667924584768398791167808474306715681704372526273116237705 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G021082F04AtanDown * q11EdgeS005G021082F04AtanH0) - (((-q11EdgeS005G021082F04AtanDown) * q11EdgeS005G021082F04AtanP6) / (13 : Rat))) = q11EdgeS005G021082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-1875726603917171489363786648402765130339701781962214383168361299975570267712096077285220306272281260381944661019802581054551467793323718076528285554483416010871 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-1875726603917171489363786648402765130339701781962214383168361299975570267712096077285220306272281260381944661019802581054551467793323718076528285554483416010871 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G021082F04AtanDown * q11EdgeS005G021082F04AtanH0) + (((-q11EdgeS005G021082F04AtanDown) * q11EdgeS005G021082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G021082F04AtanUp - q11EdgeS005G021082F04AtanDown)) = q11EdgeS005G021082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_76c1e99af6f296c8 : q11EdgeS005G021082F04AtanShifted.lo = N3.frac (2717791303021226452936696808552504050330856870854476073316487822818643649705566903411288173903957379365862707714503938959448279143428838151131575628674736621013139887250940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_345d0bfc692757a2 : q11EdgeS005G021082F04AtanShifted.hi = N3.frac (2717791303034637288399684613178469521559804417031196450860346849048203506591560795651545795499291001571260982788358796319528427435163938256051256682637037623010839348651285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F04AtanShifted_exact : atanS q11EdgeS005G021082F04AtanReduced = q11EdgeS005G021082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G021082F04AtanReduced q11EdgeS005G021082F04AtanRatio q11EdgeS005G021082F04AtanIndex q11EdgeS005G021082F04AtanSeries q11EdgeS005G021082F04AtanShifted
    q11EdgeS005G021082F04AtanIndex_exact q11EdgeS005G021082F04AtanRatio_exact q11EdgeS005G021082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G021082F04AtanSeries.lo = N3.frac (-1875726603945296049714817486729601207336159642022891604880840001931953142267037219080858499376948873483667924584768398791167808474306715681704372526273116237705) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7aef912e6af2b1b
  have hBridge9 : q11EdgeS005G021082F04AtanSeries.hi = N3.frac (-1875726603917171489363786648402765130339701781962214383168361299975570267712096077285220306272281260381944661019802581054551467793323718076528285554483416010871) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_171bf61ee1518dd1
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-1875726603945296049714817486729601207336159642022891604880840001931953142267037219080858499376948873483667924584768398791167808474306715681704372526273116237705 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2717791303021226452936696808552504050330856870854476073316487822818643649705566903411288173903957379365862707714503938959448279143428838151131575628674736621013139887250940899 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G021082F04AtanSeries.lo) = N3.frac (2717791303021226452936696808552504050330856870854476073316487822818643649705566903411288173903957379365862707714503938959448279143428838151131575628674736621013139887250940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-1875726603917171489363786648402765130339701781962214383168361299975570267712096077285220306272281260381944661019802581054551467793323718076528285554483416010871 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2717791303034637288399684613178469521559804417031196450860346849048203506591560795651545795499291001571260982788358796319528427435163938256051256682637037623010839348651285533 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G021082F04AtanSeries.hi) = N3.frac (2717791303034637288399684613178469521559804417031196450860346849048203506591560795651545795499291001571260982788358796319528427435163938256051256682637037623010839348651285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G021082F04AtanShifted.lo = N3.frac (2717791303021226452936696808552504050330856870854476073316487822818643649705566903411288173903957379365862707714503938959448279143428838151131575628674736621013139887250940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76c1e99af6f296c8
  have hBridge21 : q11EdgeS005G021082F04AtanShifted.hi = N3.frac (2717791303034637288399684613178469521559804417031196450860346849048203506591560795651545795499291001571260982788358796319528427435163938256051256682637037623010839348651285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_345d0bfc692757a2
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2717791303021226452936696808552504050330856870854476073316487822818643649705566903411288173903957379365862707714503938959448279143428838151131575628674736621013139887250940899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2717791303021226452936696808552504050330856870854476073316487822818643649705566903411288173903957379365862707714503938959448279143428838151131575628674736621013139887250940899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G021082F04AtanSeries.lo) = q11EdgeS005G021082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2717791303034637288399684613178469521559804417031196450860346849048203506591560795651545795499291001571260982788358796319528427435163938256051256682637037623010839348651285533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2717791303034637288399684613178469521559804417031196450860346849048203506591560795651545795499291001571260982788358796319528427435163938256051256682637037623010839348651285533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G021082F04AtanSeries.hi) = q11EdgeS005G021082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G021082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_87620cab45425abe : q11EdgeS005G021082F04AtanPositive.lo = N3.frac (20443581675425859641573284014686928935369628396900730107027435477624413647593140856957060152200596349915415843209494298090700788024568157151052515295977906520474080383494726627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_287c8c9ea2e47ebe : q11EdgeS005G021082F04AtanPositive.hi = N3.frac (20443581675439270477109996759279235261865948008024250086477093824335978431200272179035262947225454254783172568937759331830211781659566228955277292010494911287515371607526792221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F04AtanPositive_exact : atanP q11EdgeS005G021082F04AtanMagnitude = q11EdgeS005G021082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G021082F04AtanMagnitude q11EdgeS005G021082F04AtanReduced q11EdgeS005G021082F04AtanShifted q11EdgeS005G021082F04AtanPositive
    q11EdgeS005G021082F04AtanReduced_exact q11EdgeS005G021082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082F04AtanMagnitude = N3.frac (125832821487645759741661) (23459739352850000000000) := by simp only [q11EdgeS005G021082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 23459739352850000000000 < (125832821487645759741661 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G021082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G021082F04AtanShifted.lo = N3.frac (2717791303021226452936696808552504050330856870854476073316487822818643649705566903411288173903957379365862707714503938959448279143428838151131575628674736621013139887250940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76c1e99af6f296c8
  have hBridge24 : q11EdgeS005G021082F04AtanShifted.hi = N3.frac (2717791303034637288399684613178469521559804417031196450860346849048203506591560795651545795499291001571260982788358796319528427435163938256051256682637037623010839348651285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_345d0bfc692757a2
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2717791303034637288399684613178469521559804417031196450860346849048203506591560795651545795499291001571260982788358796319528427435163938256051256682637037623010839348651285533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20443581675425859641573284014686928935369628396900730107027435477624413647593140856957060152200596349915415843209494298090700788024568157151052515295977906520474080383494726627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G021082F04AtanShifted.hi) = N3.frac (20443581675425859641573284014686928935369628396900730107027435477624413647593140856957060152200596349915415843209494298090700788024568157151052515295977906520474080383494726627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2717791303021226452936696808552504050330856870854476073316487822818643649705566903411288173903957379365862707714503938959448279143428838151131575628674736621013139887250940899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20443581675439270477109996759279235261865948008024250086477093824335978431200272179035262947225454254783172568937759331830211781659566228955277292010494911287515371607526792221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G021082F04AtanShifted.lo) = N3.frac (20443581675439270477109996759279235261865948008024250086477093824335978431200272179035262947225454254783172568937759331830211781659566228955277292010494911287515371607526792221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G021082F04AtanPositive.lo = N3.frac (20443581675425859641573284014686928935369628396900730107027435477624413647593140856957060152200596349915415843209494298090700788024568157151052515295977906520474080383494726627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_87620cab45425abe
  have hBridge46 : q11EdgeS005G021082F04AtanPositive.hi = N3.frac (20443581675439270477109996759279235261865948008024250086477093824335978431200272179035262947225454254783172568937759331830211781659566228955277292010494911287515371607526792221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_287c8c9ea2e47ebe
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20443581675425859641573284014686928935369628396900730107027435477624413647593140856957060152200596349915415843209494298090700788024568157151052515295977906520474080383494726627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20443581675425859641573284014686928935369628396900730107027435477624413647593140856957060152200596349915415843209494298090700788024568157151052515295977906520474080383494726627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G021082F04AtanShifted.hi) = q11EdgeS005G021082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20443581675439270477109996759279235261865948008024250086477093824335978431200272179035262947225454254783172568937759331830211781659566228955277292010494911287515371607526792221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20443581675439270477109996759279235261865948008024250086477093824335978431200272179035262947225454254783172568937759331830211781659566228955277292010494911287515371607526792221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G021082F04AtanShifted.lo) = q11EdgeS005G021082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G021082F04AtanValue_exact : atanI q11EdgeS005G021082F04AtanArgument = q11EdgeS005G021082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G021082F04AtanArgument q11EdgeS005G021082F04AtanMagnitude q11EdgeS005G021082F04AtanPositive q11EdgeS005G021082F04AtanValue
    q11EdgeS005G021082F04AtanMagnitude_exact q11EdgeS005G021082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082F04AtanArgument = N3.frac (125832821487645759741661) (23459739352850000000000) := by simp only [q11EdgeS005G021082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 23459739352850000000000 ≤ (125832821487645759741661 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G021082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082F04AtanPositive.lo = N3.frac (20443581675425859641573284014686928935369628396900730107027435477624413647593140856957060152200596349915415843209494298090700788024568157151052515295977906520474080383494726627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_87620cab45425abe
  have hBridge10 : q11EdgeS005G021082F04AtanPositive.hi = N3.frac (20443581675439270477109996759279235261865948008024250086477093824335978431200272179035262947225454254783172568937759331830211781659566228955277292010494911287515371607526792221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_287c8c9ea2e47ebe
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1524447207131 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20443581675425859641573284014686928935369628396900730107027435477624413647593140856957060152200596349915415843209494298090700788024568157151052515295977906520474080383494726627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1300640924898492982986080351015006718552096776532642677033962714739575689599749735249471227731445904883829172867749687577710575459548002170904828036387241672957197164899991552 rfl
  have hInt13 : (20443581675425859641573284014686928935369628396900730107027435477624413647593140856957060152200596349915415843209494298090700788024568157151052515295977906520474080383494726627 : Int) * 1099511627776 < ((1524447207131 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13444347068369678070488332638344913662607767319868342667193523252849458996305106797222218903150589371002339895784844652283308556651392750837813524489956950327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS005G021082F04AtanPositive.lo) = N3.frac (1524447207131) 1099511627776 := root129_rdn_cert (1524447207131 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1524447207133 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20443581675439270477109996759279235261865948008024250086477093824335978431200272179035262947225454254783172568937759331830211781659566228955277292010494911287515371607526792221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1301022542437578344322937893646380836965001483683574772704048735104701823694575529192170461097562152054326403488448325580596575433120688330919636551564838813317128443444330495 rfl
  have hInt17 : (20443581675439270477109996759279235261865948008024250086477093824335978431200272179035262947225454254783172568937759331830211781659566228955277292010494911287515371607526792221 : Int) * 1099511627776 ≤ (1524447207133 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13443965450830592709151475095713539544194862612717410571523437232484332862210281003279519669784473123831842665164146014280422556677820064677798715974779353186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS005G021082F04AtanPositive.hi) = N3.frac (1524447207133) 1099511627776 := root129_rup_cert (1524447207133 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G021082F04AtanValue.lo = N3.frac (1524447207131) (1099511627776) := by simp only [q11EdgeS005G021082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G021082F04AtanValue.hi = N3.frac (1524447207133) (1099511627776) := by simp only [q11EdgeS005G021082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1524447207131 : Int) * 1099511627776 = (1524447207131 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G021082F04AtanPositive.lo) = q11EdgeS005G021082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1524447207133 : Int) * 1099511627776 = (1524447207133 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G021082F04AtanPositive.hi) = q11EdgeS005G021082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G021082F04 : EV := ⟨⟨((567498550297 : Rat) / 137438953472), ((2269994201227 : Rat) / 549755813888)⟩, ⟨((1752994703365 : Rat) / 1099511627776), ((3505989406761 : Rat) / 2199023255552)⟩, ⟨((1524447207131 : Rat) / 1099511627776), ((1524447207133 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G021082F04AtU_exact : edge q11EdgeS005G021082F04U q11EdgeS005G021082Y = q11EdgeS005G021082F04 := by
  refine q11Edge082_exact q11EdgeS005G021082F04U q11EdgeS005G021082Y q11EdgeS005G021082F04LogArgument q11EdgeS005G021082F04AtanArgument q11EdgeS005G021082F04LogValue q11EdgeS005G021082F04AtanValue q11EdgeS005G021082F04
    q11EdgeS005G021082F04LogArgument_exact q11EdgeS005G021082F04AtanArgument_exact q11EdgeS005G021082F04LogValue_exact q11EdgeS005G021082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082F04U = N3.frac (125832821487645759741661) (25989659636683470445000) := by simp only [q11EdgeS005G021082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G021082Y = N3.frac (4691947870570000000) (5197931927336694089) := by simp only [q11EdgeS005G021082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (25989659636683470445000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 25989659636683470445000 ≤ (125832821487645759741661 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G021082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (5197931927336694089 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 5197931927336694089 ≤ (4691947870570000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G021082F04LogValue.lo = N3.frac (1752994703365) (549755813888) := by simp only [q11EdgeS005G021082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G021082F04LogValue.hi = N3.frac (3505989406761) (1099511627776) := by simp only [q11EdgeS005G021082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1752994703365 : Int) * (1099511627776 : Int) = (1752994703365 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F04LogValue.lo) = N3.frac (1752994703365) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (3505989406761 : Int) * (2199023255552 : Int) = (3505989406761 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F04LogValue.hi) = N3.frac (3505989406761) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G021082F04AtanValue.lo = N3.frac (1524447207131) (1099511627776) := by simp only [q11EdgeS005G021082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G021082F04AtanValue.hi = N3.frac (1524447207133) (1099511627776) := by simp only [q11EdgeS005G021082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1752994703365 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (653483075589 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F04LogValue.lo) - (1 : Rat)) = N3.frac (653483075589) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (28575932972474047351054737080320000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (125832821487645759741661 : Int) * (653483075589 : Int) * (28575932972474047351054737080320000 : Int) = (82229619195788357442915188375413329 : Int) * 25989659636683470445000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F04LogValue.lo) - (1 : Rat))) = N3.frac (82229619195788357442915188375413329) (28575932972474047351054737080320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (4691947870570000000 : Int) * (1524447207131 : Int) * (44649895269490698986023026688 : Int) = (55879897088239681008083359375 : Int) * 5197931927336694089 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G021082Y * q11EdgeS005G021082F04AtanValue.lo) = N3.frac (55879897088239681008083359375) (44649895269490698986023026688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (28575932972474047351054737080320000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (28575932972474047351054737080320000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((82229619195788357442915188375413329 : Int) * 44649895269490698986023026688 + (55879897088239681008083359375 : Int) * 28575932972474047351054737080320000) * (28575932972474047351054737080320000 : Int) = (117992753332261753288088538375413329 : Int) * 28575932972474047351054737080320000 * 44649895269490698986023026688 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082F04AtanValue.lo)) = N3.frac (117992753332261753288088538375413329) (28575932972474047351054737080320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((3505989406761 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1306966151209 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F04LogValue.hi) - (1 : Rat)) = N3.frac (1306966151209) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (57151865944948094702109474160640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (125832821487645759741661 : Int) * (1306966151209 : Int) * (57151865944948094702109474160640000 : Int) = (164459238395477532351947395302818149 : Int) * 25989659636683470445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F04LogValue.hi) - (1 : Rat))) = N3.frac (164459238395477532351947395302818149) (57151865944948094702109474160640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (4691947870570000000 : Int) * (1524447207133 : Int) * (44649895269490698986023026688 : Int) = (55879897088312992693561015625 : Int) * 5197931927336694089 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G021082Y * q11EdgeS005G021082F04AtanValue.hi) = N3.frac (55879897088312992693561015625) (44649895269490698986023026688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (57151865944948094702109474160640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (57151865944948094702109474160640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((164459238395477532351947395302818149 : Int) * 44649895269490698986023026688 + (55879897088312992693561015625 : Int) * 57151865944948094702109474160640000) * (57151865944948094702109474160640000 : Int) = (235985506668518162999705495302818149 : Int) * 57151865944948094702109474160640000 * 44649895269490698986023026688 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082F04AtanValue.hi)) = N3.frac (235985506668518162999705495302818149) (57151865944948094702109474160640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (28575932972474047351054737080320000 : Nat) := by decide +kernel
  have hInt79 : (4539988402376 : Int) * 28575932972474047351054737080320000 ≤ (117992753332261753288088538375413329 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (117992753332261753288088538375413329 : Int) * 1099511627776 < ((4539988402376 : Int)+1) * 28575932972474047351054737080320000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082F04AtanValue.lo))) = N3.frac (4539988402376) 1099511627776 := root129_rdn_cert (4539988402376 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (57151865944948094702109474160640000 : Nat) := by decide +kernel
  have hInt83 : ((4539988402454 : Int)-1) * 57151865944948094702109474160640000 < (235985506668518162999705495302818149 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (235985506668518162999705495302818149 : Int) * 1099511627776 ≤ (4539988402454 : Int) * 57151865944948094702109474160640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082F04AtanValue.hi))) = N3.frac (4539988402454) 1099511627776 := root129_rup_cert (4539988402454 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G021082F04.g.lo = N3.frac (567498550297) (137438953472) := by simp only [q11EdgeS005G021082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (4539988402376 : Int) * 137438953472 = (567498550297 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082F04AtanValue.lo))) = q11EdgeS005G021082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G021082F04.g.hi = N3.frac (2269994201227) (549755813888) := by simp only [q11EdgeS005G021082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4539988402454 : Int) * 549755813888 = (2269994201227 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082F04AtanValue.hi))) = q11EdgeS005G021082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G021082F04.l.lo = N3.frac (1752994703365) (1099511627776) := by simp only [q11EdgeS005G021082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1752994703365 : Int) * 1099511627776 = (1752994703365 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F04LogValue.lo) = q11EdgeS005G021082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G021082F04.l.hi = N3.frac (3505989406761) (2199023255552) := by simp only [q11EdgeS005G021082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (3505989406761 : Int) * 2199023255552 = (3505989406761 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F04LogValue.hi) = q11EdgeS005G021082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G021082F04.a.lo = N3.frac (1524447207131) (1099511627776) := by simp only [q11EdgeS005G021082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1524447207131 : Int) * 1099511627776 = (1524447207131 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G021082F04AtanValue.lo = q11EdgeS005G021082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G021082F04.a.hi = N3.frac (1524447207133) (1099511627776) := by simp only [q11EdgeS005G021082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1524447207133 : Int) * 1099511627776 = (1524447207133 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G021082F04AtanValue.hi = q11EdgeS005G021082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G021082F04_exact : edge (q11EdgeS005G021082X + frequencyEdge 4) q11EdgeS005G021082Y = q11EdgeS005G021082F04 := by
  rw [q11EdgeS005G021082F04U_exact]
  exact q11EdgeS005G021082F04AtU_exact

end Li2Lean.P0.Q11Data
end
