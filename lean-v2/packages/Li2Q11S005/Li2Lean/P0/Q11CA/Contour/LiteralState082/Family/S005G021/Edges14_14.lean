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

def q11EdgeS005G021082E0U : Rat := ((8879353122570142739161 : Rat) / 25989659636683470445000)
def q11EdgeS005G021082E0LogArgument : Rat := ((629202282378955081109357276764302008082983921 : Rat) / 675462408030653980970098047889188498025000000)
def q11EdgeS005G021082E0AtanArgument : Rat := ((8879353122570142739161 : Rat) / 23459739352850000000000)
theorem q11EdgeS005G021082E0U_exact : q11EdgeS005G021082X = q11EdgeS005G021082E0U := by
  have hBridge1 : q11EdgeS005G021082X = N3.frac (8879353122570142739161) (25989659636683470445000) := by simp only [q11EdgeS005G021082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082E0U = N3.frac (8879353122570142739161) (25989659636683470445000) := by simp only [q11EdgeS005G021082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8879353122570142739161 : Int) * 25989659636683470445000 = (8879353122570142739161 : Int) * 25989659636683470445000 := by decide +kernel
  have hBridge6 : q11EdgeS005G021082X = q11EdgeS005G021082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS005G021082E0LogArgument_exact : q11EdgeS005G021082E0U ^ 2 + q11EdgeS005G021082Y ^ 2 = q11EdgeS005G021082E0LogArgument := by
  have hBridge1 : q11EdgeS005G021082E0U = N3.frac (8879353122570142739161) (25989659636683470445000) := by simp only [q11EdgeS005G021082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8879353122570142739161 : Int) * (8879353122570142739161 : Int) * (675462408030653980970098047889188498025000000 : Int) = (78842911875296144306234776764302008082983921 : Int) * 25989659636683470445000 * 25989659636683470445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082E0U * q11EdgeS005G021082E0U) = N3.frac (78842911875296144306234776764302008082983921) (675462408030653980970098047889188498025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082E0U ^ 2) = (q11EdgeS005G021082E0U * q11EdgeS005G021082E0U) := pow_two q11EdgeS005G021082E0U
  have hBridge8 : (q11EdgeS005G021082E0U ^ 2) = N3.frac (78842911875296144306234776764302008082983921) (675462408030653980970098047889188498025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((78842911875296144306234776764302008082983921 : Int) * 27018496321226159238803921915567539921 + (22014374820146357472124900000000000000 : Int) * 675462408030653980970098047889188498025000000) * (675462408030653980970098047889188498025000000 : Int) = (629202282378955081109357276764302008082983921 : Int) * 675462408030653980970098047889188498025000000 * 27018496321226159238803921915567539921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G021082E0U ^ 2) + (q11EdgeS005G021082Y ^ 2)) = N3.frac (629202282378955081109357276764302008082983921) (675462408030653980970098047889188498025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G021082E0LogArgument = N3.frac (629202282378955081109357276764302008082983921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (629202282378955081109357276764302008082983921 : Int) * 675462408030653980970098047889188498025000000 = (629202282378955081109357276764302008082983921 : Int) * 675462408030653980970098047889188498025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G021082E0U ^ 2) + (q11EdgeS005G021082Y ^ 2)) = q11EdgeS005G021082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G021082E0AtanArgument_exact : q11EdgeS005G021082E0U / q11EdgeS005G021082Y = q11EdgeS005G021082E0AtanArgument := by
  have hBridge1 : q11EdgeS005G021082E0U = N3.frac (8879353122570142739161) (25989659636683470445000) := by simp only [q11EdgeS005G021082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082Y = N3.frac (4691947870570000000) (5197931927336694089) := by simp only [q11EdgeS005G021082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4691947870570000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8879353122570142739161 : Int) * 5197931927336694089 * (23459739352850000000000 : Int) = (8879353122570142739161 : Int) * 25989659636683470445000 * (4691947870570000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082E0U / q11EdgeS005G021082Y) = N3.frac (8879353122570142739161) (23459739352850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G021082E0AtanArgument = N3.frac (8879353122570142739161) (23459739352850000000000) := by simp only [q11EdgeS005G021082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8879353122570142739161 : Int) * 23459739352850000000000 = (8879353122570142739161 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G021082E0U / q11EdgeS005G021082Y) = q11EdgeS005G021082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G021082E0LogK : Int := 0
def q11EdgeS005G021082E0LogDown : Rat := ((1024209811639 : Rat) / 1099511627776)
def q11EdgeS005G021082E0LogUp : Rat := ((128026226455 : Rat) / 137438953472)
def q11EdgeS005G021082E0LogY : Rat := ((-75301816137 : Rat) / 2123721439415)
theorem q11EdgeS005G021082E0LogK_exact : logRed q11EdgeS005G021082E0LogArgument = q11EdgeS005G021082E0LogK := by
  have hBridge1 : q11EdgeS005G021082E0LogArgument = N3.frac (629202282378955081109357276764302008082983921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (675462408030653980970098047889188498025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (227067722252939774776611512747411267968054481 : Int) * 629202282378955081109357276764302008082983921 + (-211516625348092692070896142108043486990504703 : Int) * 675462408030653980970098047889188498025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G021082E0LogArgument.num = (629202282378955081109357276764302008082983921 : Int) ∧ q11EdgeS005G021082E0LogArgument.den = (675462408030653980970098047889188498025000000 : Nat) := N3.canonical hInt2 (227067722252939774776611512747411267968054481) (-211516625348092692070896142108043486990504703) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 629202282378955081109357276764302008082983921 := by decide +kernel
  have hInt6 : (629202282378955081109357276764302008082983921 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 629202282378955081109357276764302008082983921 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 148 ≤ 675462408030653980970098047889188498025000000 := by decide +kernel
  have hInt9 : (675462408030653980970098047889188498025000000 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 675462408030653980970098047889188498025000000 = 148 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (629202282378955081109357276764302008082983921 : Int) * 1 * (675462408030653980970098047889188498025000000 : Int) = (629202282378955081109357276764302008082983921 : Int) * 675462408030653980970098047889188498025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082E0LogArgument / pow2z (0 : Int)) = N3.frac (629202282378955081109357276764302008082983921) (675462408030653980970098047889188498025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (675462408030653980970098047889188498025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (629202282378955081109357276764302008082983921 : Int) * 3 ≤ (4 : Int) * 675462408030653980970098047889188498025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G021082E0LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (675462408030653980970098047889188498025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 675462408030653980970098047889188498025000000 ≤ (629202282378955081109357276764302008082983921 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G021082E0LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 148 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G021082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G021082E0LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 629202282378955081109357276764302008082983921 : Int) - (Nat.log2 675462408030653980970098047889188498025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G021082E0LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G021082E0LogDown_exact : rdn (q11EdgeS005G021082E0LogArgument / pow2z q11EdgeS005G021082E0LogK) = q11EdgeS005G021082E0LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G021082E0LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G021082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G021082E0LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082E0LogArgument = N3.frac (629202282378955081109357276764302008082983921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (629202282378955081109357276764302008082983921 : Int) * 1 * (675462408030653980970098047889188498025000000 : Int) = (629202282378955081109357276764302008082983921 : Int) * 675462408030653980970098047889188498025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082E0LogArgument / pow2z q11EdgeS005G021082E0LogK) = N3.frac (629202282378955081109357276764302008082983921) (675462408030653980970098047889188498025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (675462408030653980970098047889188498025000000 : Nat) := by decide +kernel
  have hInt17 : (1024209811639 : Int) * 675462408030653980970098047889188498025000000 ≤ (629202282378955081109357276764302008082983921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (629202282378955081109357276764302008082983921 : Int) * 1099511627776 < ((1024209811639 : Int)+1) * 675462408030653980970098047889188498025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G021082E0LogArgument / pow2z q11EdgeS005G021082E0LogK)) = N3.frac (1024209811639) 1099511627776 := root129_rdn_cert (1024209811639 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G021082E0LogDown = N3.frac (1024209811639) (1099511627776) := by simp only [q11EdgeS005G021082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1024209811639 : Int) * 1099511627776 = (1024209811639 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G021082E0LogArgument / pow2z q11EdgeS005G021082E0LogK)) = q11EdgeS005G021082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G021082E0LogUp_exact : rup (q11EdgeS005G021082E0LogArgument / pow2z q11EdgeS005G021082E0LogK) = q11EdgeS005G021082E0LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G021082E0LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G021082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G021082E0LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082E0LogArgument = N3.frac (629202282378955081109357276764302008082983921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (629202282378955081109357276764302008082983921 : Int) * 1 * (675462408030653980970098047889188498025000000 : Int) = (629202282378955081109357276764302008082983921 : Int) * 675462408030653980970098047889188498025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082E0LogArgument / pow2z q11EdgeS005G021082E0LogK) = N3.frac (629202282378955081109357276764302008082983921) (675462408030653980970098047889188498025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (675462408030653980970098047889188498025000000 : Nat) := by decide +kernel
  have hInt17 : ((1024209811640 : Int)-1) * 675462408030653980970098047889188498025000000 < (629202282378955081109357276764302008082983921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (629202282378955081109357276764302008082983921 : Int) * 1099511627776 ≤ (1024209811640 : Int) * 675462408030653980970098047889188498025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G021082E0LogArgument / pow2z q11EdgeS005G021082E0LogK)) = N3.frac (1024209811640) 1099511627776 := root129_rup_cert (1024209811640 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G021082E0LogUp = N3.frac (128026226455) (137438953472) := by simp only [q11EdgeS005G021082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1024209811640 : Int) * 137438953472 = (128026226455 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G021082E0LogArgument / pow2z q11EdgeS005G021082E0LogK)) = q11EdgeS005G021082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G021082E0LogY_exact : logCoordinate q11EdgeS005G021082E0LogDown = q11EdgeS005G021082E0LogY := by
  have hBridge1 : q11EdgeS005G021082E0LogDown = N3.frac (1024209811639) (1099511627776) := by simp only [q11EdgeS005G021082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1024209811639 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-75301816137 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G021082E0LogDown - (1 : Rat)) = N3.frac (-75301816137) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1024209811639 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2123721439415 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G021082E0LogDown + (1 : Rat)) = N3.frac (2123721439415) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2123721439415 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2123721439415 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-75301816137 : Int) * 1099511627776 * (2123721439415 : Int) = (-75301816137 : Int) * 1099511627776 * (2123721439415 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G021082E0LogDown - (1 : Rat)) / (q11EdgeS005G021082E0LogDown + (1 : Rat))) = N3.frac (-75301816137) (2123721439415) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G021082E0LogDown = ((q11EdgeS005G021082E0LogDown - (1 : Rat)) / (q11EdgeS005G021082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G021082E0LogDown = N3.frac (-75301816137) (2123721439415) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G021082E0LogY = N3.frac (-75301816137) (2123721439415) := by simp only [q11EdgeS005G021082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2123721439415 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2123721439415 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-75301816137 : Int) * 2123721439415 = (-75301816137 : Int) * 2123721439415 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G021082E0LogDown = q11EdgeS005G021082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G021082E0LogH0 : Rat := ((143763401955989577142831080300574902749124664558379131631561222924950811261181874090937344143043075398967545668204318732107868 : Rat) / 143703133709038208859202203555137461082008827324439345765457853756201946599812699121799686950995379574062194429223960673828125)
def q11EdgeS005G021082E0LogH1 : Rat := ((31885917088502481462996042974350278271247653435154547693184047555023224073184655122388003847276055341 : Rat) / 95585582437440369996038579538599173802357753021629604644698705289892487298799249704528974885652734375)
def q11EdgeS005G021082E0LogH2 : Rat := ((1414152488634125650752576956047710177965894916814724061203617356596826366688 : Rat) / 7064412224226999663185079970123276382418856367014383536480736923227253328125)
def q11EdgeS005G021082E0LogH3 : Rat := ((223979253833577832471857073564585733984126562552727 : Rat) / 1566321576995276374707365694267478503786853362198125)
def q11EdgeS005G021082E0LogH4 : Rat := ((49663153546161889653389396 : Rat) / 446509082470861032038680275)
def q11EdgeS005G021082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G021082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G021082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G021082E0LogP1 : Rat := ((5670363513530553602769 : Rat) / 4510192752230919515542225)
def q11EdgeS005G021082E0LogP2 : Rat := ((32153022375578564750945553860405165844467361 : Rat) / 20341838662276316554641112912564655893335757950625)
def q11EdgeS005G021082E0LogP3 : Rat := ((182319324928212177689945079429042060601181653570640295684379722609 : Rat) / 91745613301649346275130908702899693278166965805381604369879700301652640625)
def q11EdgeS005G021082E0LogP4 : Rat := ((1033816847884455851390412128531786538692097427834357457056766205036649869764253794304321 : Rat) / 413790400162079523792374803197399020789427502258136816643717338917283494799996751967657899937890625)
def q11EdgeS005G021082E0LogP5 : Rat := ((5862117333917184952831932539447615062480485242672239639820827789012944762298144968984468507898708758534264849 : Rat) / 1866274463753742972197431215001785208857257497719991503447504594236388916880684404179216713649290643818989538041869619140625)
def q11EdgeS005G021082E0LogP6 : Rat := ((33240336242279010391575183769168686763311254179127310754887377750204539365924589697729316024306551974276504425611464028371785766881 : Rat) / 8417257560095777461114631856602967899562634073932196794826758723893103249386555151175830666875047929345684072563474060036501528159940596035400390625)
theorem q11EdgeS005G021082E0LogH6_exact : hsum (q11EdgeS005G021082E0LogY ^ 2) 6 0 = q11EdgeS005G021082E0LogH6 := by
  have hBridge1 : q11EdgeS005G021082E0LogY = N3.frac (-75301816137) (2123721439415) := by simp only [q11EdgeS005G021082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2123721439415 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2123721439415 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4510192752230919515542225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-75301816137 : Int) * (-75301816137 : Int) * (4510192752230919515542225 : Int) = (5670363513530553602769 : Int) * 2123721439415 * 2123721439415 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082E0LogY * q11EdgeS005G021082E0LogY) = N3.frac (5670363513530553602769) (4510192752230919515542225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082E0LogY ^ 2) = (q11EdgeS005G021082E0LogY * q11EdgeS005G021082E0LogY) := pow_two q11EdgeS005G021082E0LogY
  have hBridge8 : (q11EdgeS005G021082E0LogY ^ 2) = N3.frac (5670363513530553602769) (4510192752230919515542225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G021082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G021082E0LogH5_exact : hsum (q11EdgeS005G021082E0LogY ^ 2) 5 1 = q11EdgeS005G021082E0LogH5 := by
  have hBridge1 : q11EdgeS005G021082E0LogY = N3.frac (-75301816137) (2123721439415) := by simp only [q11EdgeS005G021082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2123721439415 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2123721439415 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4510192752230919515542225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-75301816137 : Int) * (-75301816137 : Int) * (4510192752230919515542225 : Int) = (5670363513530553602769 : Int) * 2123721439415 * 2123721439415 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082E0LogY * q11EdgeS005G021082E0LogY) = N3.frac (5670363513530553602769) (4510192752230919515542225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082E0LogY ^ 2) = (q11EdgeS005G021082E0LogY * q11EdgeS005G021082E0LogY) := pow_two q11EdgeS005G021082E0LogY
  have hBridge8 : (q11EdgeS005G021082E0LogY ^ 2) = N3.frac (5670363513530553602769) (4510192752230919515542225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4510192752230919515542225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5670363513530553602769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4510192752230919515542225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082E0LogY ^ 2) * q11EdgeS005G021082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G021082E0LogY ^ 2) * q11EdgeS005G021082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G021082E0LogY ^ 2) * q11EdgeS005G021082E0LogH6)) = q11EdgeS005G021082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082E0LogY ^ 2) 5 0 q11EdgeS005G021082E0LogH6 q11EdgeS005G021082E0LogH5 q11EdgeS005G021082E0LogH6_exact hBridge32
theorem q11EdgeS005G021082E0LogH4_exact : hsum (q11EdgeS005G021082E0LogY ^ 2) 4 2 = q11EdgeS005G021082E0LogH4 := by
  have hBridge1 : q11EdgeS005G021082E0LogY = N3.frac (-75301816137) (2123721439415) := by simp only [q11EdgeS005G021082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2123721439415 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2123721439415 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4510192752230919515542225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-75301816137 : Int) * (-75301816137 : Int) * (4510192752230919515542225 : Int) = (5670363513530553602769 : Int) * 2123721439415 * 2123721439415 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082E0LogY * q11EdgeS005G021082E0LogY) = N3.frac (5670363513530553602769) (4510192752230919515542225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082E0LogY ^ 2) = (q11EdgeS005G021082E0LogY * q11EdgeS005G021082E0LogY) := pow_two q11EdgeS005G021082E0LogY
  have hBridge8 : (q11EdgeS005G021082E0LogY ^ 2) = N3.frac (5670363513530553602769) (4510192752230919515542225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082E0LogH4 = N3.frac (49663153546161889653389396) (446509082470861032038680275) := by simp only [q11EdgeS005G021082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4510192752230919515542225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (49612120274540114670964475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5670363513530553602769 : Int) * (1 : Int) * (49612120274540114670964475 : Int) = (5670363513530553602769 : Int) * 4510192752230919515542225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082E0LogY ^ 2) * q11EdgeS005G021082E0LogH5) = N3.frac (5670363513530553602769) (49612120274540114670964475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (49612120274540114670964475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (446509082470861032038680275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 49612120274540114670964475 + (5670363513530553602769 : Int) * 9) * (446509082470861032038680275 : Int) = (49663153546161889653389396 : Int) * 9 * 49612120274540114670964475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G021082E0LogY ^ 2) * q11EdgeS005G021082E0LogH5)) = N3.frac (49663153546161889653389396) (446509082470861032038680275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (446509082470861032038680275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (446509082470861032038680275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (49663153546161889653389396 : Int) * 446509082470861032038680275 = (49663153546161889653389396 : Int) * 446509082470861032038680275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G021082E0LogY ^ 2) * q11EdgeS005G021082E0LogH5)) = q11EdgeS005G021082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082E0LogY ^ 2) 4 1 q11EdgeS005G021082E0LogH5 q11EdgeS005G021082E0LogH4 q11EdgeS005G021082E0LogH5_exact hBridge32
theorem q11EdgeS005G021082E0LogH3_exact : hsum (q11EdgeS005G021082E0LogY ^ 2) 3 3 = q11EdgeS005G021082E0LogH3 := by
  have hBridge1 : q11EdgeS005G021082E0LogY = N3.frac (-75301816137) (2123721439415) := by simp only [q11EdgeS005G021082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2123721439415 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2123721439415 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4510192752230919515542225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-75301816137 : Int) * (-75301816137 : Int) * (4510192752230919515542225 : Int) = (5670363513530553602769 : Int) * 2123721439415 * 2123721439415 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082E0LogY * q11EdgeS005G021082E0LogY) = N3.frac (5670363513530553602769) (4510192752230919515542225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082E0LogY ^ 2) = (q11EdgeS005G021082E0LogY * q11EdgeS005G021082E0LogY) := pow_two q11EdgeS005G021082E0LogY
  have hBridge8 : (q11EdgeS005G021082E0LogY ^ 2) = N3.frac (5670363513530553602769) (4510192752230919515542225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082E0LogH3 = N3.frac (223979253833577832471857073564585733984126562552727) (1566321576995276374707365694267478503786853362198125) := by simp only [q11EdgeS005G021082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082E0LogH4 = N3.frac (49663153546161889653389396) (446509082470861032038680275) := by simp only [q11EdgeS005G021082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4510192752230919515542225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (446509082470861032038680275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (223760225285039482101052242038211214826693337456875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5670363513530553602769 : Int) * (49663153546161889653389396 : Int) * (223760225285039482101052242038211214826693337456875 : Int) = (31289792648335767257833075196359879633317870836 : Int) * 4510192752230919515542225 * 446509082470861032038680275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082E0LogY ^ 2) * q11EdgeS005G021082E0LogH4) = N3.frac (31289792648335767257833075196359879633317870836) (223760225285039482101052242038211214826693337456875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (223760225285039482101052242038211214826693337456875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1566321576995276374707365694267478503786853362198125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 223760225285039482101052242038211214826693337456875 + (31289792648335767257833075196359879633317870836 : Int) * 7) * (1566321576995276374707365694267478503786853362198125 : Int) = (223979253833577832471857073564585733984126562552727 : Int) * 7 * 223760225285039482101052242038211214826693337456875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G021082E0LogY ^ 2) * q11EdgeS005G021082E0LogH4)) = N3.frac (223979253833577832471857073564585733984126562552727) (1566321576995276374707365694267478503786853362198125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1566321576995276374707365694267478503786853362198125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1566321576995276374707365694267478503786853362198125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (223979253833577832471857073564585733984126562552727 : Int) * 1566321576995276374707365694267478503786853362198125 = (223979253833577832471857073564585733984126562552727 : Int) * 1566321576995276374707365694267478503786853362198125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G021082E0LogY ^ 2) * q11EdgeS005G021082E0LogH4)) = q11EdgeS005G021082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082E0LogY ^ 2) 3 2 q11EdgeS005G021082E0LogH4 q11EdgeS005G021082E0LogH3 q11EdgeS005G021082E0LogH4_exact hBridge32
theorem q11EdgeS005G021082E0LogH2_exact : hsum (q11EdgeS005G021082E0LogY ^ 2) 2 4 = q11EdgeS005G021082E0LogH2 := by
  have hBridge1 : q11EdgeS005G021082E0LogY = N3.frac (-75301816137) (2123721439415) := by simp only [q11EdgeS005G021082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2123721439415 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2123721439415 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4510192752230919515542225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-75301816137 : Int) * (-75301816137 : Int) * (4510192752230919515542225 : Int) = (5670363513530553602769 : Int) * 2123721439415 * 2123721439415 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082E0LogY * q11EdgeS005G021082E0LogY) = N3.frac (5670363513530553602769) (4510192752230919515542225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082E0LogY ^ 2) = (q11EdgeS005G021082E0LogY * q11EdgeS005G021082E0LogY) := pow_two q11EdgeS005G021082E0LogY
  have hBridge8 : (q11EdgeS005G021082E0LogY ^ 2) = N3.frac (5670363513530553602769) (4510192752230919515542225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082E0LogH2 = N3.frac (1414152488634125650752576956047710177965894916814724061203617356596826366688) (7064412224226999663185079970123276382418856367014383536480736923227253328125) := by simp only [q11EdgeS005G021082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082E0LogH3 = N3.frac (223979253833577832471857073564585733984126562552727) (1566321576995276374707365694267478503786853362198125) := by simp only [q11EdgeS005G021082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4510192752230919515542225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1566321576995276374707365694267478503786853362198125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7064412224226999663185079970123276382418856367014383536480736923227253328125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5670363513530553602769 : Int) * (223979253833577832471857073564585733984126562552727 : Int) * (7064412224226999663185079970123276382418856367014383536480736923227253328125 : Int) = (1270043788725718115560962023054901482123643411847353907469971951375701063 : Int) * 4510192752230919515542225 * 1566321576995276374707365694267478503786853362198125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082E0LogY ^ 2) * q11EdgeS005G021082E0LogH3) = N3.frac (1270043788725718115560962023054901482123643411847353907469971951375701063) (7064412224226999663185079970123276382418856367014383536480736923227253328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7064412224226999663185079970123276382418856367014383536480736923227253328125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7064412224226999663185079970123276382418856367014383536480736923227253328125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7064412224226999663185079970123276382418856367014383536480736923227253328125 + (1270043788725718115560962023054901482123643411847353907469971951375701063 : Int) * 5) * (7064412224226999663185079970123276382418856367014383536480736923227253328125 : Int) = (1414152488634125650752576956047710177965894916814724061203617356596826366688 : Int) * 5 * 7064412224226999663185079970123276382418856367014383536480736923227253328125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G021082E0LogY ^ 2) * q11EdgeS005G021082E0LogH3)) = N3.frac (1414152488634125650752576956047710177965894916814724061203617356596826366688) (7064412224226999663185079970123276382418856367014383536480736923227253328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7064412224226999663185079970123276382418856367014383536480736923227253328125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7064412224226999663185079970123276382418856367014383536480736923227253328125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1414152488634125650752576956047710177965894916814724061203617356596826366688 : Int) * 7064412224226999663185079970123276382418856367014383536480736923227253328125 = (1414152488634125650752576956047710177965894916814724061203617356596826366688 : Int) * 7064412224226999663185079970123276382418856367014383536480736923227253328125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G021082E0LogY ^ 2) * q11EdgeS005G021082E0LogH3)) = q11EdgeS005G021082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082E0LogY ^ 2) 2 3 q11EdgeS005G021082E0LogH3 q11EdgeS005G021082E0LogH2 q11EdgeS005G021082E0LogH3_exact hBridge32
theorem q11EdgeS005G021082E0LogH1_exact : hsum (q11EdgeS005G021082E0LogY ^ 2) 1 5 = q11EdgeS005G021082E0LogH1 := by
  have hBridge1 : q11EdgeS005G021082E0LogY = N3.frac (-75301816137) (2123721439415) := by simp only [q11EdgeS005G021082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2123721439415 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2123721439415 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4510192752230919515542225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-75301816137 : Int) * (-75301816137 : Int) * (4510192752230919515542225 : Int) = (5670363513530553602769 : Int) * 2123721439415 * 2123721439415 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082E0LogY * q11EdgeS005G021082E0LogY) = N3.frac (5670363513530553602769) (4510192752230919515542225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082E0LogY ^ 2) = (q11EdgeS005G021082E0LogY * q11EdgeS005G021082E0LogY) := pow_two q11EdgeS005G021082E0LogY
  have hBridge8 : (q11EdgeS005G021082E0LogY ^ 2) = N3.frac (5670363513530553602769) (4510192752230919515542225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082E0LogH1 = N3.frac (31885917088502481462996042974350278271247653435154547693184047555023224073184655122388003847276055341) (95585582437440369996038579538599173802357753021629604644698705289892487298799249704528974885652734375) := by simp only [q11EdgeS005G021082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082E0LogH2 = N3.frac (1414152488634125650752576956047710177965894916814724061203617356596826366688) (7064412224226999663185079970123276382418856367014383536480736923227253328125) := by simp only [q11EdgeS005G021082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4510192752230919515542225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7064412224226999663185079970123276382418856367014383536480736923227253328125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (31861860812480123332012859846199724600785917673876534881566235096630829099599749901509658295217578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5670363513530553602769 : Int) * (1414152488634125650752576956047710177965894916814724061203617356596826366688 : Int) * (31861860812480123332012859846199724600785917673876534881566235096630829099599749901509658295217578125 : Int) = (8018758674119376994394376050184556820578587092670937205937486130798324528301740292781850686159072 : Int) * 4510192752230919515542225 * 7064412224226999663185079970123276382418856367014383536480736923227253328125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082E0LogY ^ 2) * q11EdgeS005G021082E0LogH2) = N3.frac (8018758674119376994394376050184556820578587092670937205937486130798324528301740292781850686159072) (31861860812480123332012859846199724600785917673876534881566235096630829099599749901509658295217578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (31861860812480123332012859846199724600785917673876534881566235096630829099599749901509658295217578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (95585582437440369996038579538599173802357753021629604644698705289892487298799249704528974885652734375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 31861860812480123332012859846199724600785917673876534881566235096630829099599749901509658295217578125 + (8018758674119376994394376050184556820578587092670937205937486130798324528301740292781850686159072 : Int) * 3) * (95585582437440369996038579538599173802357753021629604644698705289892487298799249704528974885652734375 : Int) = (31885917088502481462996042974350278271247653435154547693184047555023224073184655122388003847276055341 : Int) * 3 * 31861860812480123332012859846199724600785917673876534881566235096630829099599749901509658295217578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G021082E0LogY ^ 2) * q11EdgeS005G021082E0LogH2)) = N3.frac (31885917088502481462996042974350278271247653435154547693184047555023224073184655122388003847276055341) (95585582437440369996038579538599173802357753021629604644698705289892487298799249704528974885652734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (95585582437440369996038579538599173802357753021629604644698705289892487298799249704528974885652734375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (95585582437440369996038579538599173802357753021629604644698705289892487298799249704528974885652734375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (31885917088502481462996042974350278271247653435154547693184047555023224073184655122388003847276055341 : Int) * 95585582437440369996038579538599173802357753021629604644698705289892487298799249704528974885652734375 = (31885917088502481462996042974350278271247653435154547693184047555023224073184655122388003847276055341 : Int) * 95585582437440369996038579538599173802357753021629604644698705289892487298799249704528974885652734375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G021082E0LogY ^ 2) * q11EdgeS005G021082E0LogH2)) = q11EdgeS005G021082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082E0LogY ^ 2) 1 4 q11EdgeS005G021082E0LogH2 q11EdgeS005G021082E0LogH1 q11EdgeS005G021082E0LogH2_exact hBridge32
theorem q11EdgeS005G021082E0LogH0_exact : hsum (q11EdgeS005G021082E0LogY ^ 2) 0 6 = q11EdgeS005G021082E0LogH0 := by
  have hBridge1 : q11EdgeS005G021082E0LogY = N3.frac (-75301816137) (2123721439415) := by simp only [q11EdgeS005G021082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2123721439415 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2123721439415 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4510192752230919515542225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-75301816137 : Int) * (-75301816137 : Int) * (4510192752230919515542225 : Int) = (5670363513530553602769 : Int) * 2123721439415 * 2123721439415 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082E0LogY * q11EdgeS005G021082E0LogY) = N3.frac (5670363513530553602769) (4510192752230919515542225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082E0LogY ^ 2) = (q11EdgeS005G021082E0LogY * q11EdgeS005G021082E0LogY) := pow_two q11EdgeS005G021082E0LogY
  have hBridge8 : (q11EdgeS005G021082E0LogY ^ 2) = N3.frac (5670363513530553602769) (4510192752230919515542225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082E0LogH0 = N3.frac (143763401955989577142831080300574902749124664558379131631561222924950811261181874090937344143043075398967545668204318732107868) (143703133709038208859202203555137461082008827324439345765457853756201946599812699121799686950995379574062194429223960673828125) := by simp only [q11EdgeS005G021082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082E0LogH1 = N3.frac (31885917088502481462996042974350278271247653435154547693184047555023224073184655122388003847276055341) (95585582437440369996038579538599173802357753021629604644698705289892487298799249704528974885652734375) := by simp only [q11EdgeS005G021082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4510192752230919515542225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (95585582437440369996038579538599173802357753021629604644698705289892487298799249704528974885652734375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (143703133709038208859202203555137461082008827324439345765457853756201946599812699121799686950995379574062194429223960673828125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5670363513530553602769 : Int) * (31885917088502481462996042974350278271247653435154547693184047555023224073184655122388003847276055341 : Int) * (143703133709038208859202203555137461082008827324439345765457853756201946599812699121799686950995379574062194429223960673828125 : Int) = (60268246951368283628876745437441667115837233939785866103369168748864661369174969137657192047695824905351238980358058279743 : Int) * 4510192752230919515542225 * 95585582437440369996038579538599173802357753021629604644698705289892487298799249704528974885652734375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082E0LogY ^ 2) * q11EdgeS005G021082E0LogH1) = N3.frac (60268246951368283628876745437441667115837233939785866103369168748864661369174969137657192047695824905351238980358058279743) (143703133709038208859202203555137461082008827324439345765457853756201946599812699121799686950995379574062194429223960673828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (143703133709038208859202203555137461082008827324439345765457853756201946599812699121799686950995379574062194429223960673828125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (143703133709038208859202203555137461082008827324439345765457853756201946599812699121799686950995379574062194429223960673828125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 143703133709038208859202203555137461082008827324439345765457853756201946599812699121799686950995379574062194429223960673828125 + (60268246951368283628876745437441667115837233939785866103369168748864661369174969137657192047695824905351238980358058279743 : Int) * 1) * (143703133709038208859202203555137461082008827324439345765457853756201946599812699121799686950995379574062194429223960673828125 : Int) = (143763401955989577142831080300574902749124664558379131631561222924950811261181874090937344143043075398967545668204318732107868 : Int) * 1 * 143703133709038208859202203555137461082008827324439345765457853756201946599812699121799686950995379574062194429223960673828125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G021082E0LogY ^ 2) * q11EdgeS005G021082E0LogH1)) = N3.frac (143763401955989577142831080300574902749124664558379131631561222924950811261181874090937344143043075398967545668204318732107868) (143703133709038208859202203555137461082008827324439345765457853756201946599812699121799686950995379574062194429223960673828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (143703133709038208859202203555137461082008827324439345765457853756201946599812699121799686950995379574062194429223960673828125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (143703133709038208859202203555137461082008827324439345765457853756201946599812699121799686950995379574062194429223960673828125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (143763401955989577142831080300574902749124664558379131631561222924950811261181874090937344143043075398967545668204318732107868 : Int) * 143703133709038208859202203555137461082008827324439345765457853756201946599812699121799686950995379574062194429223960673828125 = (143763401955989577142831080300574902749124664558379131631561222924950811261181874090937344143043075398967545668204318732107868 : Int) * 143703133709038208859202203555137461082008827324439345765457853756201946599812699121799686950995379574062194429223960673828125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G021082E0LogY ^ 2) * q11EdgeS005G021082E0LogH1)) = q11EdgeS005G021082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082E0LogY ^ 2) 0 5 q11EdgeS005G021082E0LogH1 q11EdgeS005G021082E0LogH0 q11EdgeS005G021082E0LogH1_exact hBridge32
theorem q11EdgeS005G021082E0LogP0_exact : (q11EdgeS005G021082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G021082E0LogP0 := by
  have hBridge1 : q11EdgeS005G021082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G021082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G021082E0LogP1_exact : (q11EdgeS005G021082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G021082E0LogP1 := by
  have hBridge1 : q11EdgeS005G021082E0LogP1 = N3.frac (5670363513530553602769) (4510192752230919515542225) := by simp only [q11EdgeS005G021082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082E0LogY = N3.frac (-75301816137) (2123721439415) := by simp only [q11EdgeS005G021082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2123721439415 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2123721439415 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4510192752230919515542225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-75301816137 : Int) * (-75301816137 : Int) * (4510192752230919515542225 : Int) = (5670363513530553602769 : Int) * 2123721439415 * 2123721439415 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082E0LogY * q11EdgeS005G021082E0LogY) = N3.frac (5670363513530553602769) (4510192752230919515542225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082E0LogY ^ 2) = (q11EdgeS005G021082E0LogY * q11EdgeS005G021082E0LogY) := pow_two q11EdgeS005G021082E0LogY
  have hBridge10 : (q11EdgeS005G021082E0LogY ^ 2) = N3.frac (5670363513530553602769) (4510192752230919515542225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4510192752230919515542225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4510192752230919515542225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (5670363513530553602769 : Int) * (4510192752230919515542225 : Int) = (5670363513530553602769 : Int) * 1 * 4510192752230919515542225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082E0LogP0 * (q11EdgeS005G021082E0LogY ^ 2)) = N3.frac (5670363513530553602769) (4510192752230919515542225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4510192752230919515542225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4510192752230919515542225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5670363513530553602769 : Int) * 4510192752230919515542225 = (5670363513530553602769 : Int) * 4510192752230919515542225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082E0LogP0 * (q11EdgeS005G021082E0LogY ^ 2)) = q11EdgeS005G021082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082E0LogY ^ 2) 0 q11EdgeS005G021082E0LogP0 q11EdgeS005G021082E0LogP1 q11EdgeS005G021082E0LogP0_exact hBridge19
theorem q11EdgeS005G021082E0LogP2_exact : (q11EdgeS005G021082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G021082E0LogP2 := by
  have hBridge1 : q11EdgeS005G021082E0LogP2 = N3.frac (32153022375578564750945553860405165844467361) (20341838662276316554641112912564655893335757950625) := by simp only [q11EdgeS005G021082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082E0LogP1 = N3.frac (5670363513530553602769) (4510192752230919515542225) := by simp only [q11EdgeS005G021082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082E0LogY = N3.frac (-75301816137) (2123721439415) := by simp only [q11EdgeS005G021082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2123721439415 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2123721439415 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4510192752230919515542225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-75301816137 : Int) * (-75301816137 : Int) * (4510192752230919515542225 : Int) = (5670363513530553602769 : Int) * 2123721439415 * 2123721439415 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082E0LogY * q11EdgeS005G021082E0LogY) = N3.frac (5670363513530553602769) (4510192752230919515542225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082E0LogY ^ 2) = (q11EdgeS005G021082E0LogY * q11EdgeS005G021082E0LogY) := pow_two q11EdgeS005G021082E0LogY
  have hBridge10 : (q11EdgeS005G021082E0LogY ^ 2) = N3.frac (5670363513530553602769) (4510192752230919515542225) := hBridge9.trans hBridge8
  have hInt11 : (4510192752230919515542225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4510192752230919515542225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (20341838662276316554641112912564655893335757950625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5670363513530553602769 : Int) * (5670363513530553602769 : Int) * (20341838662276316554641112912564655893335757950625 : Int) = (32153022375578564750945553860405165844467361 : Int) * 4510192752230919515542225 * 4510192752230919515542225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082E0LogP1 * (q11EdgeS005G021082E0LogY ^ 2)) = N3.frac (32153022375578564750945553860405165844467361) (20341838662276316554641112912564655893335757950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20341838662276316554641112912564655893335757950625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (20341838662276316554641112912564655893335757950625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (32153022375578564750945553860405165844467361 : Int) * 20341838662276316554641112912564655893335757950625 = (32153022375578564750945553860405165844467361 : Int) * 20341838662276316554641112912564655893335757950625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082E0LogP1 * (q11EdgeS005G021082E0LogY ^ 2)) = q11EdgeS005G021082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082E0LogY ^ 2) 1 q11EdgeS005G021082E0LogP1 q11EdgeS005G021082E0LogP2 q11EdgeS005G021082E0LogP1_exact hBridge19
theorem q11EdgeS005G021082E0LogP3_exact : (q11EdgeS005G021082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G021082E0LogP3 := by
  have hBridge1 : q11EdgeS005G021082E0LogP3 = N3.frac (182319324928212177689945079429042060601181653570640295684379722609) (91745613301649346275130908702899693278166965805381604369879700301652640625) := by simp only [q11EdgeS005G021082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082E0LogP2 = N3.frac (32153022375578564750945553860405165844467361) (20341838662276316554641112912564655893335757950625) := by simp only [q11EdgeS005G021082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082E0LogY = N3.frac (-75301816137) (2123721439415) := by simp only [q11EdgeS005G021082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2123721439415 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2123721439415 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4510192752230919515542225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-75301816137 : Int) * (-75301816137 : Int) * (4510192752230919515542225 : Int) = (5670363513530553602769 : Int) * 2123721439415 * 2123721439415 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082E0LogY * q11EdgeS005G021082E0LogY) = N3.frac (5670363513530553602769) (4510192752230919515542225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082E0LogY ^ 2) = (q11EdgeS005G021082E0LogY * q11EdgeS005G021082E0LogY) := pow_two q11EdgeS005G021082E0LogY
  have hBridge10 : (q11EdgeS005G021082E0LogY ^ 2) = N3.frac (5670363513530553602769) (4510192752230919515542225) := hBridge9.trans hBridge8
  have hInt11 : (20341838662276316554641112912564655893335757950625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4510192752230919515542225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (91745613301649346275130908702899693278166965805381604369879700301652640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (32153022375578564750945553860405165844467361 : Int) * (5670363513530553602769 : Int) * (91745613301649346275130908702899693278166965805381604369879700301652640625 : Int) = (182319324928212177689945079429042060601181653570640295684379722609 : Int) * 20341838662276316554641112912564655893335757950625 * 4510192752230919515542225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082E0LogP2 * (q11EdgeS005G021082E0LogY ^ 2)) = N3.frac (182319324928212177689945079429042060601181653570640295684379722609) (91745613301649346275130908702899693278166965805381604369879700301652640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (91745613301649346275130908702899693278166965805381604369879700301652640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (91745613301649346275130908702899693278166965805381604369879700301652640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (182319324928212177689945079429042060601181653570640295684379722609 : Int) * 91745613301649346275130908702899693278166965805381604369879700301652640625 = (182319324928212177689945079429042060601181653570640295684379722609 : Int) * 91745613301649346275130908702899693278166965805381604369879700301652640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082E0LogP2 * (q11EdgeS005G021082E0LogY ^ 2)) = q11EdgeS005G021082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082E0LogY ^ 2) 2 q11EdgeS005G021082E0LogP2 q11EdgeS005G021082E0LogP3 q11EdgeS005G021082E0LogP2_exact hBridge19
theorem q11EdgeS005G021082E0LogP4_exact : (q11EdgeS005G021082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G021082E0LogP4 := by
  have hBridge1 : q11EdgeS005G021082E0LogP4 = N3.frac (1033816847884455851390412128531786538692097427834357457056766205036649869764253794304321) (413790400162079523792374803197399020789427502258136816643717338917283494799996751967657899937890625) := by simp only [q11EdgeS005G021082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082E0LogP3 = N3.frac (182319324928212177689945079429042060601181653570640295684379722609) (91745613301649346275130908702899693278166965805381604369879700301652640625) := by simp only [q11EdgeS005G021082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082E0LogY = N3.frac (-75301816137) (2123721439415) := by simp only [q11EdgeS005G021082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2123721439415 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2123721439415 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4510192752230919515542225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-75301816137 : Int) * (-75301816137 : Int) * (4510192752230919515542225 : Int) = (5670363513530553602769 : Int) * 2123721439415 * 2123721439415 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082E0LogY * q11EdgeS005G021082E0LogY) = N3.frac (5670363513530553602769) (4510192752230919515542225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082E0LogY ^ 2) = (q11EdgeS005G021082E0LogY * q11EdgeS005G021082E0LogY) := pow_two q11EdgeS005G021082E0LogY
  have hBridge10 : (q11EdgeS005G021082E0LogY ^ 2) = N3.frac (5670363513530553602769) (4510192752230919515542225) := hBridge9.trans hBridge8
  have hInt11 : (91745613301649346275130908702899693278166965805381604369879700301652640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4510192752230919515542225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (413790400162079523792374803197399020789427502258136816643717338917283494799996751967657899937890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (182319324928212177689945079429042060601181653570640295684379722609 : Int) * (5670363513530553602769 : Int) * (413790400162079523792374803197399020789427502258136816643717338917283494799996751967657899937890625 : Int) = (1033816847884455851390412128531786538692097427834357457056766205036649869764253794304321 : Int) * 91745613301649346275130908702899693278166965805381604369879700301652640625 * 4510192752230919515542225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082E0LogP3 * (q11EdgeS005G021082E0LogY ^ 2)) = N3.frac (1033816847884455851390412128531786538692097427834357457056766205036649869764253794304321) (413790400162079523792374803197399020789427502258136816643717338917283494799996751967657899937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (413790400162079523792374803197399020789427502258136816643717338917283494799996751967657899937890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (413790400162079523792374803197399020789427502258136816643717338917283494799996751967657899937890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1033816847884455851390412128531786538692097427834357457056766205036649869764253794304321 : Int) * 413790400162079523792374803197399020789427502258136816643717338917283494799996751967657899937890625 = (1033816847884455851390412128531786538692097427834357457056766205036649869764253794304321 : Int) * 413790400162079523792374803197399020789427502258136816643717338917283494799996751967657899937890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082E0LogP3 * (q11EdgeS005G021082E0LogY ^ 2)) = q11EdgeS005G021082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082E0LogY ^ 2) 3 q11EdgeS005G021082E0LogP3 q11EdgeS005G021082E0LogP4 q11EdgeS005G021082E0LogP3_exact hBridge19
theorem q11EdgeS005G021082E0LogP5_exact : (q11EdgeS005G021082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G021082E0LogP5 := by
  have hBridge1 : q11EdgeS005G021082E0LogP5 = N3.frac (5862117333917184952831932539447615062480485242672239639820827789012944762298144968984468507898708758534264849) (1866274463753742972197431215001785208857257497719991503447504594236388916880684404179216713649290643818989538041869619140625) := by simp only [q11EdgeS005G021082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082E0LogP4 = N3.frac (1033816847884455851390412128531786538692097427834357457056766205036649869764253794304321) (413790400162079523792374803197399020789427502258136816643717338917283494799996751967657899937890625) := by simp only [q11EdgeS005G021082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082E0LogY = N3.frac (-75301816137) (2123721439415) := by simp only [q11EdgeS005G021082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2123721439415 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2123721439415 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4510192752230919515542225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-75301816137 : Int) * (-75301816137 : Int) * (4510192752230919515542225 : Int) = (5670363513530553602769 : Int) * 2123721439415 * 2123721439415 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082E0LogY * q11EdgeS005G021082E0LogY) = N3.frac (5670363513530553602769) (4510192752230919515542225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082E0LogY ^ 2) = (q11EdgeS005G021082E0LogY * q11EdgeS005G021082E0LogY) := pow_two q11EdgeS005G021082E0LogY
  have hBridge10 : (q11EdgeS005G021082E0LogY ^ 2) = N3.frac (5670363513530553602769) (4510192752230919515542225) := hBridge9.trans hBridge8
  have hInt11 : (413790400162079523792374803197399020789427502258136816643717338917283494799996751967657899937890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4510192752230919515542225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1866274463753742972197431215001785208857257497719991503447504594236388916880684404179216713649290643818989538041869619140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1033816847884455851390412128531786538692097427834357457056766205036649869764253794304321 : Int) * (5670363513530553602769 : Int) * (1866274463753742972197431215001785208857257497719991503447504594236388916880684404179216713649290643818989538041869619140625 : Int) = (5862117333917184952831932539447615062480485242672239639820827789012944762298144968984468507898708758534264849 : Int) * 413790400162079523792374803197399020789427502258136816643717338917283494799996751967657899937890625 * 4510192752230919515542225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082E0LogP4 * (q11EdgeS005G021082E0LogY ^ 2)) = N3.frac (5862117333917184952831932539447615062480485242672239639820827789012944762298144968984468507898708758534264849) (1866274463753742972197431215001785208857257497719991503447504594236388916880684404179216713649290643818989538041869619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1866274463753742972197431215001785208857257497719991503447504594236388916880684404179216713649290643818989538041869619140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1866274463753742972197431215001785208857257497719991503447504594236388916880684404179216713649290643818989538041869619140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5862117333917184952831932539447615062480485242672239639820827789012944762298144968984468507898708758534264849 : Int) * 1866274463753742972197431215001785208857257497719991503447504594236388916880684404179216713649290643818989538041869619140625 = (5862117333917184952831932539447615062480485242672239639820827789012944762298144968984468507898708758534264849 : Int) * 1866274463753742972197431215001785208857257497719991503447504594236388916880684404179216713649290643818989538041869619140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082E0LogP4 * (q11EdgeS005G021082E0LogY ^ 2)) = q11EdgeS005G021082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082E0LogY ^ 2) 4 q11EdgeS005G021082E0LogP4 q11EdgeS005G021082E0LogP5 q11EdgeS005G021082E0LogP4_exact hBridge19
theorem q11EdgeS005G021082E0LogP6_exact : (q11EdgeS005G021082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G021082E0LogP6 := by
  have hBridge1 : q11EdgeS005G021082E0LogP6 = N3.frac (33240336242279010391575183769168686763311254179127310754887377750204539365924589697729316024306551974276504425611464028371785766881) (8417257560095777461114631856602967899562634073932196794826758723893103249386555151175830666875047929345684072563474060036501528159940596035400390625) := by simp only [q11EdgeS005G021082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082E0LogP5 = N3.frac (5862117333917184952831932539447615062480485242672239639820827789012944762298144968984468507898708758534264849) (1866274463753742972197431215001785208857257497719991503447504594236388916880684404179216713649290643818989538041869619140625) := by simp only [q11EdgeS005G021082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082E0LogY = N3.frac (-75301816137) (2123721439415) := by simp only [q11EdgeS005G021082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2123721439415 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2123721439415 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4510192752230919515542225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-75301816137 : Int) * (-75301816137 : Int) * (4510192752230919515542225 : Int) = (5670363513530553602769 : Int) * 2123721439415 * 2123721439415 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082E0LogY * q11EdgeS005G021082E0LogY) = N3.frac (5670363513530553602769) (4510192752230919515542225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082E0LogY ^ 2) = (q11EdgeS005G021082E0LogY * q11EdgeS005G021082E0LogY) := pow_two q11EdgeS005G021082E0LogY
  have hBridge10 : (q11EdgeS005G021082E0LogY ^ 2) = N3.frac (5670363513530553602769) (4510192752230919515542225) := hBridge9.trans hBridge8
  have hInt11 : (1866274463753742972197431215001785208857257497719991503447504594236388916880684404179216713649290643818989538041869619140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4510192752230919515542225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8417257560095777461114631856602967899562634073932196794826758723893103249386555151175830666875047929345684072563474060036501528159940596035400390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5862117333917184952831932539447615062480485242672239639820827789012944762298144968984468507898708758534264849 : Int) * (5670363513530553602769 : Int) * (8417257560095777461114631856602967899562634073932196794826758723893103249386555151175830666875047929345684072563474060036501528159940596035400390625 : Int) = (33240336242279010391575183769168686763311254179127310754887377750204539365924589697729316024306551974276504425611464028371785766881 : Int) * 1866274463753742972197431215001785208857257497719991503447504594236388916880684404179216713649290643818989538041869619140625 * 4510192752230919515542225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082E0LogP5 * (q11EdgeS005G021082E0LogY ^ 2)) = N3.frac (33240336242279010391575183769168686763311254179127310754887377750204539365924589697729316024306551974276504425611464028371785766881) (8417257560095777461114631856602967899562634073932196794826758723893103249386555151175830666875047929345684072563474060036501528159940596035400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8417257560095777461114631856602967899562634073932196794826758723893103249386555151175830666875047929345684072563474060036501528159940596035400390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8417257560095777461114631856602967899562634073932196794826758723893103249386555151175830666875047929345684072563474060036501528159940596035400390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (33240336242279010391575183769168686763311254179127310754887377750204539365924589697729316024306551974276504425611464028371785766881 : Int) * 8417257560095777461114631856602967899562634073932196794826758723893103249386555151175830666875047929345684072563474060036501528159940596035400390625 = (33240336242279010391575183769168686763311254179127310754887377750204539365924589697729316024306551974276504425611464028371785766881 : Int) * 8417257560095777461114631856602967899562634073932196794826758723893103249386555151175830666875047929345684072563474060036501528159940596035400390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082E0LogP5 * (q11EdgeS005G021082E0LogY ^ 2)) = q11EdgeS005G021082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082E0LogY ^ 2) 5 q11EdgeS005G021082E0LogP5 q11EdgeS005G021082E0LogP6 q11EdgeS005G021082E0LogP5_exact hBridge19
def q11EdgeS005G021082E0LogPositive : QI := ⟨((-4875283119 : Rat) / 68719476736), ((-39002264951 : Rat) / 549755813888)⟩
theorem q11EdgeS005G021082E0LogPositive_exact : logPos q11EdgeS005G021082E0LogArgument q11EdgeS005G021082E0LogK = q11EdgeS005G021082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G021082E0LogArgument q11EdgeS005G021082E0LogK q11EdgeS005G021082E0LogDown q11EdgeS005G021082E0LogUp q11EdgeS005G021082E0LogY q11EdgeS005G021082E0LogH0 q11EdgeS005G021082E0LogP6 q11EdgeS005G021082E0LogPositive
    q11EdgeS005G021082E0LogDown_exact q11EdgeS005G021082E0LogUp_exact q11EdgeS005G021082E0LogY_exact q11EdgeS005G021082E0LogH0_exact q11EdgeS005G021082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082E0LogDown = N3.frac (1024209811639) (1099511627776) := by simp only [q11EdgeS005G021082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G021082E0LogUp = N3.frac (128026226455) (137438953472) := by simp only [q11EdgeS005G021082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G021082E0LogY = N3.frac (-75301816137) (2123721439415) := by simp only [q11EdgeS005G021082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G021082E0LogH0 = N3.frac (143763401955989577142831080300574902749124664558379131631561222924950811261181874090937344143043075398967545668204318732107868) (143703133709038208859202203555137461082008827324439345765457853756201946599812699121799686950995379574062194429223960673828125) := by simp only [q11EdgeS005G021082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G021082E0LogP6 = N3.frac (33240336242279010391575183769168686763311254179127310754887377750204539365924589697729316024306551974276504425611464028371785766881) (8417257560095777461114631856602967899562634073932196794826758723893103249386555151175830666875047929345684072563474060036501528159940596035400390625) := by simp only [q11EdgeS005G021082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1024209811639 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G021082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2123721439415 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-75301816137 : Int) * 1 < (0 : Int) * 2123721439415 := by decide +kernel
  have hBridge16 : q11EdgeS005G021082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G021082E0LogY) = N3.frac (75301816137) (2123721439415) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-75301816137) (2123721439415))
  have hInt18 : (2123721439415 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (143703133709038208859202203555137461082008827324439345765457853756201946599812699121799686950995379574062194429223960673828125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (305185425969004832713698308802656359167272330125194510596879038165637762516379190348344737576864300076041653151965104103629618943310546875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-75301816137 : Int) * (143763401955989577142831080300574902749124664558379131631561222924950811261181874090937344143043075398967545668204318732107868 : Int) * (305185425969004832713698308802656359167272330125194510596879038165637762516379190348344737576864300076041653151965104103629618943310546875 : Int) = (-10825645261319553303897843796442974022211241328266865672857544034953515339358506568112847906646523491364082043537272416114531634587065916 : Int) * 2123721439415 * 143703133709038208859202203555137461082008827324439345765457853756201946599812699121799686950995379574062194429223960673828125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082E0LogY * q11EdgeS005G021082E0LogH0) = N3.frac (-10825645261319553303897843796442974022211241328266865672857544034953515339358506568112847906646523491364082043537272416114531634587065916) (305185425969004832713698308802656359167272330125194510596879038165637762516379190348344737576864300076041653151965104103629618943310546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (305185425969004832713698308802656359167272330125194510596879038165637762516379190348344737576864300076041653151965104103629618943310546875 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (305185425969004832713698308802656359167272330125194510596879038165637762516379190348344737576864300076041653151965104103629618943310546875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-10825645261319553303897843796442974022211241328266865672857544034953515339358506568112847906646523491364082043537272416114531634587065916 : Int) * (305185425969004832713698308802656359167272330125194510596879038165637762516379190348344737576864300076041653151965104103629618943310546875 : Int) = (-21651290522639106607795687592885948044422482656533731345715088069907030678717013136225695813293046982728164087074544832229063269174131832 : Int) * 1 * 305185425969004832713698308802656359167272330125194510596879038165637762516379190348344737576864300076041653151965104103629618943310546875 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G021082E0LogY * q11EdgeS005G021082E0LogH0)) = N3.frac (-21651290522639106607795687592885948044422482656533731345715088069907030678717013136225695813293046982728164087074544832229063269174131832) (305185425969004832713698308802656359167272330125194510596879038165637762516379190348344737576864300076041653151965104103629618943310546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2123721439415 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (8417257560095777461114631856602967899562634073932196794826758723893103249386555151175830666875047929345684072563474060036501528159940596035400390625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (17875910341453395374981880156822668859820196384440210506222533462665169785378428621403418033614176148457131397702340439733733152824676198953193559873978271484375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (75301816137 : Int) * (33240336242279010391575183769168686763311254179127310754887377750204539365924589697729316024306551974276504425611464028371785766881 : Int) * (17875910341453395374981880156822668859820196384440210506222533462665169785378428621403418033614176148457131397702340439733733152824676198953193559873978271484375 : Int) = (2503057688048151526360706861997927099988609699499517617579791993487966937475632016425577361657099799691403689856461258063841563296026605958697 : Int) * 2123721439415 * 8417257560095777461114631856602967899562634073932196794826758723893103249386555151175830666875047929345684072563474060036501528159940596035400390625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G021082E0LogY) * q11EdgeS005G021082E0LogP6) = N3.frac (2503057688048151526360706861997927099988609699499517617579791993487966937475632016425577361657099799691403689856461258063841563296026605958697) (17875910341453395374981880156822668859820196384440210506222533462665169785378428621403418033614176148457131397702340439733733152824676198953193559873978271484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2123721439415 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2123721439415 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4510192752230919515542225 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-75301816137 : Int) * (-75301816137 : Int) * (4510192752230919515542225 : Int) = (5670363513530553602769 : Int) * 2123721439415 * 2123721439415 := by decide +kernel
  have hBridge37 : (q11EdgeS005G021082E0LogY * q11EdgeS005G021082E0LogY) = N3.frac (5670363513530553602769) (4510192752230919515542225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G021082E0LogY ^ 2) = (q11EdgeS005G021082E0LogY * q11EdgeS005G021082E0LogY) := pow_two q11EdgeS005G021082E0LogY
  have hBridge39 : (q11EdgeS005G021082E0LogY ^ 2) = N3.frac (5670363513530553602769) (4510192752230919515542225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4510192752230919515542225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4510192752230919515542225 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4510192752230919515542225 - (5670363513530553602769 : Int) * 1) * (4510192752230919515542225 : Int) = (4504522388717388961939456 : Int) * 1 * 4510192752230919515542225 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G021082E0LogY ^ 2)) = N3.frac (4504522388717388961939456) (4510192752230919515542225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (17875910341453395374981880156822668859820196384440210506222533462665169785378428621403418033614176148457131397702340439733733152824676198953193559873978271484375 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4510192752230919515542225 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (17853436155683578168493557155362328416634054621810729487126703303832662736790715502004672621111401279720241827248207117781801286165499723874128258662400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4504522388717388961939456 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (2503057688048151526360706861997927099988609699499517617579791993487966937475632016425577361657099799691403689856461258063841563296026605958697 : Int) * 4510192752230919515542225 * (17853436155683578168493557155362328416634054621810729487126703303832662736790715502004672621111401279720241827248207117781801286165499723874128258662400000000000 : Int) = (2503057688048151526360706861997927099988609699499517617579791993487966937475632016425577361657099799691403689856461258063841563296026605958697 : Int) * 17875910341453395374981880156822668859820196384440210506222533462665169785378428621403418033614176148457131397702340439733733152824676198953193559873978271484375 * (4504522388717388961939456 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G021082E0LogY) * q11EdgeS005G021082E0LogP6) / ((1 : Rat) - (q11EdgeS005G021082E0LogY ^ 2))) = N3.frac (2503057688048151526360706861997927099988609699499517617579791993487966937475632016425577361657099799691403689856461258063841563296026605958697) (17853436155683578168493557155362328416634054621810729487126703303832662736790715502004672621111401279720241827248207117781801286165499723874128258662400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (17853436155683578168493557155362328416634054621810729487126703303832662736790715502004672621111401279720241827248207117781801286165499723874128258662400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (8926718077841789084246778577681164208317027310905364743563351651916331368395357751002336310555700639860120913624103558890900643082749861937064129331200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (2503057688048151526360706861997927099988609699499517617579791993487966937475632016425577361657099799691403689856461258063841563296026605958697 : Int) * (8926718077841789084246778577681164208317027310905364743563351651916331368395357751002336310555700639860120913624103558890900643082749861937064129331200000000000 : Int) = (2503057688048151526360706861997927099988609699499517617579791993487966937475632016425577361657099799691403689856461258063841563296026605958697 : Int) * 1 * 17853436155683578168493557155362328416634054621810729487126703303832662736790715502004672621111401279720241827248207117781801286165499723874128258662400000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G021082E0LogY) * q11EdgeS005G021082E0LogP6) / ((1 : Rat) - (q11EdgeS005G021082E0LogY ^ 2)))) = N3.frac (2503057688048151526360706861997927099988609699499517617579791993487966937475632016425577361657099799691403689856461258063841563296026605958697) (8926718077841789084246778577681164208317027310905364743563351651916331368395357751002336310555700639860120913624103558890900643082749861937064129331200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G021082E0LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G021082E0LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G021082E0LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G021082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((128026226455 : Int) * 1099511627776 - (1024209811639 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G021082E0LogUp - q11EdgeS005G021082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1024209811639 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1024209811639 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1024209811639 : Int) = (1 : Int) * 1099511627776 * (1024209811639 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G021082E0LogUp - q11EdgeS005G021082E0LogDown) / q11EdgeS005G021082E0LogDown) = N3.frac (1) (1024209811639) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (305185425969004832713698308802656359167272330125194510596879038165637762516379190348344737576864300076041653151965104103629618943310546875 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (8926718077841789084246778577681164208317027310905364743563351651916331368395357751002336310555700639860120913624103558890900643082749861937064129331200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (19638779771251935985342912870898561258297460083991802435839373634215929010469787052205139883222541407692266009973027829559981414782049696261541084528640000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-21651290522639106607795687592885948044422482656533731345715088069907030678717013136225695813293046982728164087074544832229063269174131832 : Int) * 8926718077841789084246778577681164208317027310905364743563351651916331368395357751002336310555700639860120913624103558890900643082749861937064129331200000000000 - (2503057688048151526360706861997927099988609699499517617579791993487966937475632016425577361657099799691403689856461258063841563296026605958697 : Int) * 305185425969004832713698308802656359167272330125194510596879038165637762516379190348344737576864300076041653151965104103629618943310546875) * (19638779771251935985342912870898561258297460083991802435839373634215929010469787052205139883222541407692266009973027829559981414782049696261541084528640000000000 : Int) = (-1393267470055035339675584921542787784516129930670416694374701386590655340368368595268116446617554319169716777042783044289021129221225877887453374131840815200039 : Int) * 305185425969004832713698308802656359167272330125194510596879038165637762516379190348344737576864300076041653151965104103629618943310546875 * 8926718077841789084246778577681164208317027310905364743563351651916331368395357751002336310555700639860120913624103558890900643082749861937064129331200000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G021082E0LogY * q11EdgeS005G021082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082E0LogY) * q11EdgeS005G021082E0LogP6) / ((1 : Rat) - (q11EdgeS005G021082E0LogY ^ 2))))) = N3.frac (-1393267470055035339675584921542787784516129930670416694374701386590655340368368595268116446617554319169716777042783044289021129221225877887453374131840815200039) (19638779771251935985342912870898561258297460083991802435839373634215929010469787052205139883222541407692266009973027829559981414782049696261541084528640000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G021082E0LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (19638779771251935985342912870898561258297460083991802435839373634215929010469787052205139883222541407692266009973027829559981414782049696261541084528640000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (19638779771251935985342912870898561258297460083991802435839373634215929010469787052205139883222541407692266009973027829559981414782049696261541084528640000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-1393267470055035339675584921542787784516129930670416694374701386590655340368368595268116446617554319169716777042783044289021129221225877887453374131840815200039 : Int) * 1 + (0 : Int) * 19638779771251935985342912870898561258297460083991802435839373634215929010469787052205139883222541407692266009973027829559981414782049696261541084528640000000000) * (19638779771251935985342912870898561258297460083991802435839373634215929010469787052205139883222541407692266009973027829559981414782049696261541084528640000000000 : Int) = (-1393267470055035339675584921542787784516129930670416694374701386590655340368368595268116446617554319169716777042783044289021129221225877887453374131840815200039 : Int) * 19638779771251935985342912870898561258297460083991802435839373634215929010469787052205139883222541407692266009973027829559981414782049696261541084528640000000000 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G021082E0LogY * q11EdgeS005G021082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082E0LogY) * q11EdgeS005G021082E0LogP6) / ((1 : Rat) - (q11EdgeS005G021082E0LogY ^ 2))))) + ((q11EdgeS005G021082E0LogK : Rat) * L2.lo)) = N3.frac (-1393267470055035339675584921542787784516129930670416694374701386590655340368368595268116446617554319169716777042783044289021129221225877887453374131840815200039) (19638779771251935985342912870898561258297460083991802435839373634215929010469787052205139883222541407692266009973027829559981414782049696261541084528640000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (305185425969004832713698308802656359167272330125194510596879038165637762516379190348344737576864300076041653151965104103629618943310546875 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (8926718077841789084246778577681164208317027310905364743563351651916331368395357751002336310555700639860120913624103558890900643082749861937064129331200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (98193898856259679926714564354492806291487300419959012179196868171079645052348935261025699416112707038461330049865139147799907073910248481307705422643200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-21651290522639106607795687592885948044422482656533731345715088069907030678717013136225695813293046982728164087074544832229063269174131832 : Int) * 8926718077841789084246778577681164208317027310905364743563351651916331368395357751002336310555700639860120913624103558890900643082749861937064129331200000000000 + (2503057688048151526360706861997927099988609699499517617579791993487966937475632016425577361657099799691403689856461258063841563296026605958697 : Int) * 305185425969004832713698308802656359167272330125194510596879038165637762516379190348344737576864300076041653151965104103629618943310546875) * (98193898856259679926714564354492806291487300419959012179196868171079645052348935261025699416112707038461330049865139147799907073910248481307705422643200000000000 : Int) = (-6966337350275176643310655470654605342645098689397687272124093543963889115086419119605309608623867234485881928757719628234224469263981712032752478146618744908861 : Int) * 305185425969004832713698308802656359167272330125194510596879038165637762516379190348344737576864300076041653151965104103629618943310546875 * 8926718077841789084246778577681164208317027310905364743563351651916331368395357751002336310555700639860120913624103558890900643082749861937064129331200000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G021082E0LogY * q11EdgeS005G021082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082E0LogY) * q11EdgeS005G021082E0LogP6) / ((1 : Rat) - (q11EdgeS005G021082E0LogY ^ 2))))) = N3.frac (-6966337350275176643310655470654605342645098689397687272124093543963889115086419119605309608623867234485881928757719628234224469263981712032752478146618744908861) (98193898856259679926714564354492806291487300419959012179196868171079645052348935261025699416112707038461330049865139147799907073910248481307705422643200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (98193898856259679926714564354492806291487300419959012179196868171079645052348935261025699416112707038461330049865139147799907073910248481307705422643200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1024209811639 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (98193898856259679926714564354492806291487300419959012179196868171079645052348935261025699416112707038461330049865139147799907073910248481307705422643200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-6966337350275176643310655470654605342645098689397687272124093543963889115086419119605309608623867234485881928757719628234224469263981712032752478146618744908861 : Int) * 1024209811639 + (1 : Int) * 98193898856259679926714564354492806291487300419959012179196868171079645052348935261025699416112707038461330049865139147799907073910248481307705422643200000000000) * (98193898856259679926714564354492806291487300419959012179196868171079645052348935261025699416112707038461330049865139147799907073910248481307705422643200000000000 : Int) = (-6966337350179303807744743343300362770392359545677468615106425813045319357201026660927150008211992528520070037187870634338254425633658540685847911157818744908861 : Int) * 98193898856259679926714564354492806291487300419959012179196868171079645052348935261025699416112707038461330049865139147799907073910248481307705422643200000000000 * 1024209811639 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G021082E0LogY * q11EdgeS005G021082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082E0LogY) * q11EdgeS005G021082E0LogP6) / ((1 : Rat) - (q11EdgeS005G021082E0LogY ^ 2))))) + ((q11EdgeS005G021082E0LogUp - q11EdgeS005G021082E0LogDown) / q11EdgeS005G021082E0LogDown)) = N3.frac (-6966337350179303807744743343300362770392359545677468615106425813045319357201026660927150008211992528520070037187870634338254425633658540685847911157818744908861) (98193898856259679926714564354492806291487300419959012179196868171079645052348935261025699416112707038461330049865139147799907073910248481307705422643200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G021082E0LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (98193898856259679926714564354492806291487300419959012179196868171079645052348935261025699416112707038461330049865139147799907073910248481307705422643200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (98193898856259679926714564354492806291487300419959012179196868171079645052348935261025699416112707038461330049865139147799907073910248481307705422643200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-6966337350179303807744743343300362770392359545677468615106425813045319357201026660927150008211992528520070037187870634338254425633658540685847911157818744908861 : Int) * 1 + (0 : Int) * 98193898856259679926714564354492806291487300419959012179196868171079645052348935261025699416112707038461330049865139147799907073910248481307705422643200000000000) * (98193898856259679926714564354492806291487300419959012179196868171079645052348935261025699416112707038461330049865139147799907073910248481307705422643200000000000 : Int) = (-6966337350179303807744743343300362770392359545677468615106425813045319357201026660927150008211992528520070037187870634338254425633658540685847911157818744908861 : Int) * 98193898856259679926714564354492806291487300419959012179196868171079645052348935261025699416112707038461330049865139147799907073910248481307705422643200000000000 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G021082E0LogY * q11EdgeS005G021082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082E0LogY) * q11EdgeS005G021082E0LogP6) / ((1 : Rat) - (q11EdgeS005G021082E0LogY ^ 2))))) + ((q11EdgeS005G021082E0LogUp - q11EdgeS005G021082E0LogDown) / q11EdgeS005G021082E0LogDown)) + ((q11EdgeS005G021082E0LogK : Rat) * L2.hi)) = N3.frac (-6966337350179303807744743343300362770392359545677468615106425813045319357201026660927150008211992528520070037187870634338254425633658540685847911157818744908861) (98193898856259679926714564354492806291487300419959012179196868171079645052348935261025699416112707038461330049865139147799907073910248481307705422643200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (19638779771251935985342912870898561258297460083991802435839373634215929010469787052205139883222541407692266009973027829559981414782049696261541084528640000000000 : Nat) := by decide +kernel
  have hInt114 : (-78004529904 : Int) * 19638779771251935985342912870898561258297460083991802435839373634215929010469787052205139883222541407692266009973027829559981414782049696261541084528640000000000 ≤ (-1393267470055035339675584921542787784516129930670416694374701386590655340368368595268116446617554319169716777042783044289021129221225877887453374131840815200039 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-1393267470055035339675584921542787784516129930670416694374701386590655340368368595268116446617554319169716777042783044289021129221225877887453374131840815200039 : Int) * 1099511627776 < ((-78004529904 : Int)+1) * 19638779771251935985342912870898561258297460083991802435839373634215929010469787052205139883222541407692266009973027829559981414782049696261541084528640000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G021082E0LogY * q11EdgeS005G021082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082E0LogY) * q11EdgeS005G021082E0LogP6) / ((1 : Rat) - (q11EdgeS005G021082E0LogY ^ 2))))) + ((q11EdgeS005G021082E0LogK : Rat) * L2.lo))) = N3.frac (-78004529904) 1099511627776 := root129_rdn_cert (-78004529904 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (98193898856259679926714564354492806291487300419959012179196868171079645052348935261025699416112707038461330049865139147799907073910248481307705422643200000000000 : Nat) := by decide +kernel
  have hInt118 : ((-78004529902 : Int)-1) * 98193898856259679926714564354492806291487300419959012179196868171079645052348935261025699416112707038461330049865139147799907073910248481307705422643200000000000 < (-6966337350179303807744743343300362770392359545677468615106425813045319357201026660927150008211992528520070037187870634338254425633658540685847911157818744908861 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-6966337350179303807744743343300362770392359545677468615106425813045319357201026660927150008211992528520070037187870634338254425633658540685847911157818744908861 : Int) * 1099511627776 ≤ (-78004529902 : Int) * 98193898856259679926714564354492806291487300419959012179196868171079645052348935261025699416112707038461330049865139147799907073910248481307705422643200000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G021082E0LogY * q11EdgeS005G021082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082E0LogY) * q11EdgeS005G021082E0LogP6) / ((1 : Rat) - (q11EdgeS005G021082E0LogY ^ 2))))) + ((q11EdgeS005G021082E0LogUp - q11EdgeS005G021082E0LogDown) / q11EdgeS005G021082E0LogDown)) + ((q11EdgeS005G021082E0LogK : Rat) * L2.hi))) = N3.frac (-78004529902) 1099511627776 := root129_rup_cert (-78004529902 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G021082E0LogPositive.lo = N3.frac (-4875283119) (68719476736) := by simp only [q11EdgeS005G021082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G021082E0LogPositive.hi = N3.frac (-39002264951) (549755813888) := by simp only [q11EdgeS005G021082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-78004529904 : Int) * 68719476736 = (-4875283119 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G021082E0LogY * q11EdgeS005G021082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082E0LogY) * q11EdgeS005G021082E0LogP6) / ((1 : Rat) - (q11EdgeS005G021082E0LogY ^ 2))))) + ((q11EdgeS005G021082E0LogK : Rat) * L2.lo))) = q11EdgeS005G021082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-78004529902 : Int) * 549755813888 = (-39002264951 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G021082E0LogY * q11EdgeS005G021082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082E0LogY) * q11EdgeS005G021082E0LogP6) / ((1 : Rat) - (q11EdgeS005G021082E0LogY ^ 2))))) + ((q11EdgeS005G021082E0LogUp - q11EdgeS005G021082E0LogDown) / q11EdgeS005G021082E0LogDown)) + ((q11EdgeS005G021082E0LogK : Rat) * L2.hi))) = q11EdgeS005G021082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G021082E0LogValue : QI := ⟨((-4875283119 : Rat) / 68719476736), ((-39002264951 : Rat) / 549755813888)⟩
theorem q11EdgeS005G021082E0LogValue_exact : logI q11EdgeS005G021082E0LogArgument = q11EdgeS005G021082E0LogValue := by
  refine q11LogI082_exact q11EdgeS005G021082E0LogArgument q11EdgeS005G021082E0LogK q11EdgeS005G021082E0LogPositive q11EdgeS005G021082E0LogValue q11EdgeS005G021082E0LogK_exact q11EdgeS005G021082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082E0LogArgument = N3.frac (629202282378955081109357276764302008082983921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (675462408030653980970098047889188498025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 675462408030653980970098047889188498025000000 < (629202282378955081109357276764302008082983921 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G021082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082E0LogPositive.lo = N3.frac (-4875283119) (68719476736) := by simp only [q11EdgeS005G021082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G021082E0LogPositive.hi = N3.frac (-39002264951) (549755813888) := by simp only [q11EdgeS005G021082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G021082E0LogValue.lo = N3.frac (-4875283119) (68719476736) := by simp only [q11EdgeS005G021082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G021082E0LogValue.hi = N3.frac (-39002264951) (549755813888) := by simp only [q11EdgeS005G021082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-4875283119 : Int) * 68719476736 = (-4875283119 : Int) * 68719476736 := by decide +kernel
  have hBridge16 : q11EdgeS005G021082E0LogPositive.lo = q11EdgeS005G021082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-39002264951 : Int) * 549755813888 = (-39002264951 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G021082E0LogPositive.hi = q11EdgeS005G021082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G021082E0AtanMagnitude : Rat := ((8879353122570142739161 : Rat) / 23459739352850000000000)
def q11EdgeS005G021082E0AtanReduced : Rat := ((8879353122570142739161 : Rat) / 23459739352850000000000)
def q11EdgeS005G021082E0AtanRatio : Rat := ((-5701033107709714521678 : Rat) / 55798831828270142739161)
def q11EdgeS005G021082E0AtanDown : Rat := ((-28084603149 : Rat) / 274877906944)
def q11EdgeS005G021082E0AtanUp : Rat := ((-112338412595 : Rat) / 1099511627776)
def q11EdgeS005G021082E0AtanIndex : Nat := 2
theorem q11EdgeS005G021082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G021082E0AtanArgument = q11EdgeS005G021082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS005G021082E0AtanArgument = N3.frac (8879353122570142739161) (23459739352850000000000) := by simp only [q11EdgeS005G021082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 23459739352850000000000 ≤ (8879353122570142739161 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G021082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G021082E0AtanMagnitude = N3.frac (8879353122570142739161) (23459739352850000000000) := by simp only [q11EdgeS005G021082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8879353122570142739161 : Int) * 23459739352850000000000 = (8879353122570142739161 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G021082E0AtanArgument = q11EdgeS005G021082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G021082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS005G021082E0AtanMagnitude = q11EdgeS005G021082E0AtanReduced := by
  have hBridge1 : q11EdgeS005G021082E0AtanMagnitude = N3.frac (8879353122570142739161) (23459739352850000000000) := by simp only [q11EdgeS005G021082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (8879353122570142739161 : Int) * 1 ≤ (1 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G021082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G021082E0AtanReduced = N3.frac (8879353122570142739161) (23459739352850000000000) := by simp only [q11EdgeS005G021082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8879353122570142739161 : Int) * 23459739352850000000000 = (8879353122570142739161 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G021082E0AtanMagnitude = q11EdgeS005G021082E0AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G021082E0AtanIndex_exact : atIdx q11EdgeS005G021082E0AtanReduced = q11EdgeS005G021082E0AtanIndex := by
  have hBridge1 : q11EdgeS005G021082E0AtanReduced = N3.frac (8879353122570142739161) (23459739352850000000000) := by simp only [q11EdgeS005G021082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 23459739352850000000000 ≤ (8879353122570142739161 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G021082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 23459739352850000000000 ≤ (8879353122570142739161 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G021082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (8879353122570142739161 : Int) * 8 < (5 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G021082E0AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G021082E0AtanIndex]
theorem q11EdgeS005G021082E0AtanRatio_exact : (q11EdgeS005G021082E0AtanReduced - (q11EdgeS005G021082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS005G021082E0AtanReduced * ((q11EdgeS005G021082E0AtanIndex : Rat) / 4)) = q11EdgeS005G021082E0AtanRatio := by
  have hBridge1 : q11EdgeS005G021082E0AtanReduced = N3.frac (8879353122570142739161) (23459739352850000000000) := by simp only [q11EdgeS005G021082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G021082E0AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G021082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G021082E0AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G021082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((8879353122570142739161 : Int) * 2 - (1 : Int) * 23459739352850000000000) * (23459739352850000000000 : Int) = (-2850516553854857260839 : Int) * 23459739352850000000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G021082E0AtanReduced - ((q11EdgeS005G021082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2850516553854857260839) (23459739352850000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (46919478705700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8879353122570142739161 : Int) * (1 : Int) * (46919478705700000000000 : Int) = (8879353122570142739161 : Int) * 23459739352850000000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082E0AtanReduced * ((q11EdgeS005G021082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (8879353122570142739161) (46919478705700000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (46919478705700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (46919478705700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 46919478705700000000000 + (8879353122570142739161 : Int) * 1) * (46919478705700000000000 : Int) = (55798831828270142739161 : Int) * 1 * 46919478705700000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G021082E0AtanReduced * ((q11EdgeS005G021082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (55798831828270142739161) (46919478705700000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (46919478705700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (55798831828270142739161 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (55798831828270142739161 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-2850516553854857260839 : Int) * 46919478705700000000000 * (55798831828270142739161 : Int) = (-5701033107709714521678 : Int) * 23459739352850000000000 * (55798831828270142739161 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G021082E0AtanReduced - ((q11EdgeS005G021082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G021082E0AtanReduced * ((q11EdgeS005G021082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-5701033107709714521678) (55798831828270142739161) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G021082E0AtanRatio = N3.frac (-5701033107709714521678) (55798831828270142739161) := by simp only [q11EdgeS005G021082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (55798831828270142739161 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (55798831828270142739161 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-5701033107709714521678 : Int) * 55798831828270142739161 = (-5701033107709714521678 : Int) * 55798831828270142739161 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G021082E0AtanReduced - ((q11EdgeS005G021082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G021082E0AtanReduced * ((q11EdgeS005G021082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G021082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G021082E0AtanDown_exact : rdn q11EdgeS005G021082E0AtanRatio = q11EdgeS005G021082E0AtanDown := by
  have hBridge1 : q11EdgeS005G021082E0AtanRatio = N3.frac (-5701033107709714521678) (55798831828270142739161) := by simp only [q11EdgeS005G021082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (55798831828270142739161 : Nat) := by decide +kernel
  have hInt3 : (-112338412596 : Int) * 55798831828270142739161 ≤ (-5701033107709714521678 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-5701033107709714521678 : Int) * 1099511627776 < ((-112338412596 : Int)+1) * 55798831828270142739161 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G021082E0AtanRatio) = N3.frac (-112338412596) 1099511627776 := root129_rdn_cert (-112338412596 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G021082E0AtanDown = N3.frac (-28084603149) (274877906944) := by simp only [q11EdgeS005G021082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-112338412596 : Int) * 274877906944 = (-28084603149 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G021082E0AtanRatio) = q11EdgeS005G021082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G021082E0AtanUp_exact : rup q11EdgeS005G021082E0AtanRatio = q11EdgeS005G021082E0AtanUp := by
  have hBridge1 : q11EdgeS005G021082E0AtanRatio = N3.frac (-5701033107709714521678) (55798831828270142739161) := by simp only [q11EdgeS005G021082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (55798831828270142739161 : Nat) := by decide +kernel
  have hInt3 : ((-112338412595 : Int)-1) * 55798831828270142739161 < (-5701033107709714521678 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-5701033107709714521678 : Int) * 1099511627776 ≤ (-112338412595 : Int) * 55798831828270142739161 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G021082E0AtanRatio) = N3.frac (-112338412595) 1099511627776 := root129_rup_cert (-112338412595 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G021082E0AtanUp = N3.frac (-112338412595) (1099511627776) := by simp only [q11EdgeS005G021082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-112338412595 : Int) * 1099511627776 = (-112338412595 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G021082E0AtanRatio) = q11EdgeS005G021082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G021082E0AtanH0 : Rat := ((944832190342827915605447404458544290197837163688039990701882841496836924296383221310024868387067251972298844254412677 : Rat) / (385 * 2 ^ 380))
def q11EdgeS005G021082E0AtanH1 : Rat := ((12470129251294262170055724521687943706924245396026261740193619794201624401903331963482457261449 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS005G021082E0AtanH2 : Rat := ((32968986364579002708289349376718856822065541222258753500112963489798837 : Rat) / (385 * 2 ^ 228))
def q11EdgeS005G021082E0AtanH3 : Rat := ((62293377427668419074266515458851404886660856055 : Rat) / (77 * 2 ^ 152))
def q11EdgeS005G021082E0AtanH4 : Rat := ((824037796578726171164687 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G021082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G021082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G021082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G021082E0AtanP1 : Rat := ((788744934036820716201 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G021082E0AtanP2 : Rat := ((622118570968748662740936716609554583872401 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G021082E0AtanP3 : Rat := ((490692871221826831401200361791262127653015563424318328817468601 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G021082E0AtanP4 : Rat := ((387031516344197966446081632757615842344631922277997894520807510670087945288649504801 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G021082E0AtanP5 : Rat := ((305269147829075123951601278343490437935717988743805829411956531530808998420624052186582006576836807981001 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G021082E0AtanP6 : Rat := ((240779493867920330579383059876682803128633450085334148173055100214563932589525448499501035913911463604124130605893169620897201 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G021082E0AtanH6_exact : hsum (-q11EdgeS005G021082E0AtanDown ^ 2) 6 0 = q11EdgeS005G021082E0AtanH6 := by
  have hBridge1 : q11EdgeS005G021082E0AtanDown = N3.frac (-28084603149) (274877906944) := by simp only [q11EdgeS005G021082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28084603149 : Int) * (-28084603149 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (788744934036820716201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G021082E0AtanDown * q11EdgeS005G021082E0AtanDown) = N3.frac (788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082E0AtanDown ^ 2) = (q11EdgeS005G021082E0AtanDown * q11EdgeS005G021082E0AtanDown) := pow_two q11EdgeS005G021082E0AtanDown
  have hBridge8 : (q11EdgeS005G021082E0AtanDown ^ 2) = N3.frac (788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082E0AtanDown ^ 2)) = N3.frac (-788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G021082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G021082E0AtanH5_exact : hsum (-q11EdgeS005G021082E0AtanDown ^ 2) 5 1 = q11EdgeS005G021082E0AtanH5 := by
  have hBridge1 : q11EdgeS005G021082E0AtanDown = N3.frac (-28084603149) (274877906944) := by simp only [q11EdgeS005G021082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28084603149 : Int) * (-28084603149 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (788744934036820716201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G021082E0AtanDown * q11EdgeS005G021082E0AtanDown) = N3.frac (788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082E0AtanDown ^ 2) = (q11EdgeS005G021082E0AtanDown * q11EdgeS005G021082E0AtanDown) := pow_two q11EdgeS005G021082E0AtanDown
  have hBridge8 : (q11EdgeS005G021082E0AtanDown ^ 2) = N3.frac (788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082E0AtanDown ^ 2)) = N3.frac (-788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-788744934036820716201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G021082E0AtanDown ^ 2)) * q11EdgeS005G021082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G021082E0AtanDown ^ 2)) * q11EdgeS005G021082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G021082E0AtanDown ^ 2)) * q11EdgeS005G021082E0AtanH6)) = q11EdgeS005G021082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082E0AtanDown ^ 2) 5 0 q11EdgeS005G021082E0AtanH6 q11EdgeS005G021082E0AtanH5 q11EdgeS005G021082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5e82f35f08089699 : q11EdgeS005G021082E0AtanH4 = N3.frac (824037796578726171164687) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G021082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082E0AtanH4_exact : hsum (-q11EdgeS005G021082E0AtanDown ^ 2) 4 2 = q11EdgeS005G021082E0AtanH4 := by
  have hBridge1 : q11EdgeS005G021082E0AtanDown = N3.frac (-28084603149) (274877906944) := by simp only [q11EdgeS005G021082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28084603149 : Int) * (-28084603149 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (788744934036820716201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G021082E0AtanDown * q11EdgeS005G021082E0AtanDown) = N3.frac (788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082E0AtanDown ^ 2) = (q11EdgeS005G021082E0AtanDown * q11EdgeS005G021082E0AtanDown) := pow_two q11EdgeS005G021082E0AtanDown
  have hBridge8 : (q11EdgeS005G021082E0AtanDown ^ 2) = N3.frac (788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082E0AtanDown ^ 2)) = N3.frac (-788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082E0AtanH4 = N3.frac (824037796578726171164687) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5e82f35f08089699
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-788744934036820716201 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-788744934036820716201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G021082E0AtanDown ^ 2)) * q11EdgeS005G021082E0AtanH5) = N3.frac (-788744934036820716201) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-788744934036820716201 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (824037796578726171164687 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G021082E0AtanDown ^ 2)) * q11EdgeS005G021082E0AtanH5)) = N3.frac (824037796578726171164687) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (824037796578726171164687 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (824037796578726171164687 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G021082E0AtanDown ^ 2)) * q11EdgeS005G021082E0AtanH5)) = q11EdgeS005G021082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082E0AtanDown ^ 2) 4 1 q11EdgeS005G021082E0AtanH5 q11EdgeS005G021082E0AtanH4 q11EdgeS005G021082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_614f5ffd9c27fd12 : q11EdgeS005G021082E0AtanH3 = N3.frac (62293377427668419074266515458851404886660856055) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G021082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082E0AtanH3_exact : hsum (-q11EdgeS005G021082E0AtanDown ^ 2) 3 3 = q11EdgeS005G021082E0AtanH3 := by
  have hBridge1 : q11EdgeS005G021082E0AtanDown = N3.frac (-28084603149) (274877906944) := by simp only [q11EdgeS005G021082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28084603149 : Int) * (-28084603149 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (788744934036820716201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G021082E0AtanDown * q11EdgeS005G021082E0AtanDown) = N3.frac (788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082E0AtanDown ^ 2) = (q11EdgeS005G021082E0AtanDown * q11EdgeS005G021082E0AtanDown) := pow_two q11EdgeS005G021082E0AtanDown
  have hBridge8 : (q11EdgeS005G021082E0AtanDown ^ 2) = N3.frac (788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082E0AtanDown ^ 2)) = N3.frac (-788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082E0AtanH3 = N3.frac (62293377427668419074266515458851404886660856055) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_614f5ffd9c27fd12
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082E0AtanH4 = N3.frac (824037796578726171164687) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5e82f35f08089699
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-788744934036820716201 : Int) * (824037796578726171164687 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-72217293056259384614009599560911587739999343 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082E0AtanDown ^ 2)) * q11EdgeS005G021082E0AtanH4) = N3.frac (-72217293056259384614009599560911587739999343) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-72217293056259384614009599560911587739999343 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62293377427668419074266515458851404886660856055 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G021082E0AtanDown ^ 2)) * q11EdgeS005G021082E0AtanH4)) = N3.frac (62293377427668419074266515458851404886660856055) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62293377427668419074266515458851404886660856055 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62293377427668419074266515458851404886660856055 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G021082E0AtanDown ^ 2)) * q11EdgeS005G021082E0AtanH4)) = q11EdgeS005G021082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082E0AtanDown ^ 2) 3 2 q11EdgeS005G021082E0AtanH4 q11EdgeS005G021082E0AtanH3 q11EdgeS005G021082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ebb0362a3ffcd9a2 : q11EdgeS005G021082E0AtanH2 = N3.frac (32968986364579002708289349376718856822065541222258753500112963489798837) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G021082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082E0AtanH2_exact : hsum (-q11EdgeS005G021082E0AtanDown ^ 2) 2 4 = q11EdgeS005G021082E0AtanH2 := by
  have hBridge1 : q11EdgeS005G021082E0AtanDown = N3.frac (-28084603149) (274877906944) := by simp only [q11EdgeS005G021082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28084603149 : Int) * (-28084603149 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (788744934036820716201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G021082E0AtanDown * q11EdgeS005G021082E0AtanDown) = N3.frac (788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082E0AtanDown ^ 2) = (q11EdgeS005G021082E0AtanDown * q11EdgeS005G021082E0AtanDown) := pow_two q11EdgeS005G021082E0AtanDown
  have hBridge8 : (q11EdgeS005G021082E0AtanDown ^ 2) = N3.frac (788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082E0AtanDown ^ 2)) = N3.frac (-788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082E0AtanH2 = N3.frac (32968986364579002708289349376718856822065541222258753500112963489798837) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ebb0362a3ffcd9a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082E0AtanH3 = N3.frac (62293377427668419074266515458851404886660856055) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_614f5ffd9c27fd12
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-788744934036820716201 : Int) * (62293377427668419074266515458851404886660856055 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-49133585870117103748082642097865633571084141262246359321336867447055 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082E0AtanDown ^ 2)) * q11EdgeS005G021082E0AtanH3) = N3.frac (-49133585870117103748082642097865633571084141262246359321336867447055) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-49133585870117103748082642097865633571084141262246359321336867447055 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (32968986364579002708289349376718856822065541222258753500112963489798837 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G021082E0AtanDown ^ 2)) * q11EdgeS005G021082E0AtanH3)) = N3.frac (32968986364579002708289349376718856822065541222258753500112963489798837) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (32968986364579002708289349376718856822065541222258753500112963489798837 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (32968986364579002708289349376718856822065541222258753500112963489798837 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G021082E0AtanDown ^ 2)) * q11EdgeS005G021082E0AtanH3)) = q11EdgeS005G021082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082E0AtanDown ^ 2) 2 3 q11EdgeS005G021082E0AtanH3 q11EdgeS005G021082E0AtanH2 q11EdgeS005G021082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_113c3cd832d05c97 : q11EdgeS005G021082E0AtanH1 = N3.frac (12470129251294262170055724521687943706924245396026261740193619794201624401903331963482457261449) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G021082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082E0AtanH1_exact : hsum (-q11EdgeS005G021082E0AtanDown ^ 2) 1 5 = q11EdgeS005G021082E0AtanH1 := by
  have hBridge1 : q11EdgeS005G021082E0AtanDown = N3.frac (-28084603149) (274877906944) := by simp only [q11EdgeS005G021082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28084603149 : Int) * (-28084603149 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (788744934036820716201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G021082E0AtanDown * q11EdgeS005G021082E0AtanDown) = N3.frac (788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082E0AtanDown ^ 2) = (q11EdgeS005G021082E0AtanDown * q11EdgeS005G021082E0AtanDown) := pow_two q11EdgeS005G021082E0AtanDown
  have hBridge8 : (q11EdgeS005G021082E0AtanDown ^ 2) = N3.frac (788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082E0AtanDown ^ 2)) = N3.frac (-788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082E0AtanH1 = N3.frac (12470129251294262170055724521687943706924245396026261740193619794201624401903331963482457261449) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_113c3cd832d05c97
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082E0AtanH2 = N3.frac (32968986364579002708289349376718856822065541222258753500112963489798837) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ebb0362a3ffcd9a2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-788744934036820716201 : Int) * (32968986364579002708289349376718856822065541222258753500112963489798837 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-26004120975390707119300306304608588384266636318635187908335124607121468212940715535756858237 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082E0AtanDown ^ 2)) * q11EdgeS005G021082E0AtanH2) = N3.frac (-26004120975390707119300306304608588384266636318635187908335124607121468212940715535756858237) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-26004120975390707119300306304608588384266636318635187908335124607121468212940715535756858237 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12470129251294262170055724521687943706924245396026261740193619794201624401903331963482457261449 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G021082E0AtanDown ^ 2)) * q11EdgeS005G021082E0AtanH2)) = N3.frac (12470129251294262170055724521687943706924245396026261740193619794201624401903331963482457261449) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12470129251294262170055724521687943706924245396026261740193619794201624401903331963482457261449 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12470129251294262170055724521687943706924245396026261740193619794201624401903331963482457261449 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G021082E0AtanDown ^ 2)) * q11EdgeS005G021082E0AtanH2)) = q11EdgeS005G021082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082E0AtanDown ^ 2) 1 4 q11EdgeS005G021082E0AtanH2 q11EdgeS005G021082E0AtanH1 q11EdgeS005G021082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_01fb99b44e620b47 : q11EdgeS005G021082E0AtanH0 = N3.frac (944832190342827915605447404458544290197837163688039990701882841496836924296383221310024868387067251972298844254412677) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G021082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082E0AtanH0_exact : hsum (-q11EdgeS005G021082E0AtanDown ^ 2) 0 6 = q11EdgeS005G021082E0AtanH0 := by
  have hBridge1 : q11EdgeS005G021082E0AtanDown = N3.frac (-28084603149) (274877906944) := by simp only [q11EdgeS005G021082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28084603149 : Int) * (-28084603149 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (788744934036820716201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G021082E0AtanDown * q11EdgeS005G021082E0AtanDown) = N3.frac (788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082E0AtanDown ^ 2) = (q11EdgeS005G021082E0AtanDown * q11EdgeS005G021082E0AtanDown) := pow_two q11EdgeS005G021082E0AtanDown
  have hBridge8 : (q11EdgeS005G021082E0AtanDown ^ 2) = N3.frac (788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082E0AtanDown ^ 2)) = N3.frac (-788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082E0AtanH0 = N3.frac (944832190342827915605447404458544290197837163688039990701882841496836924296383221310024868387067251972298844254412677) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_01fb99b44e620b47
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082E0AtanH1 = N3.frac (12470129251294262170055724521687943706924245396026261740193619794201624401903331963482457261449) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_113c3cd832d05c97
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-788744934036820716201 : Int) * (12470129251294262170055724521687943706924245396026261740193619794201624401903331963482457261449 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-3278583757914240440016997951161416986894062507534819745622968542825755830268409027130913371101030634610641762345083 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082E0AtanDown ^ 2)) * q11EdgeS005G021082E0AtanH1) = N3.frac (-3278583757914240440016997951161416986894062507534819745622968542825755830268409027130913371101030634610641762345083) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-3278583757914240440016997951161416986894062507534819745622968542825755830268409027130913371101030634610641762345083 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (944832190342827915605447404458544290197837163688039990701882841496836924296383221310024868387067251972298844254412677 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G021082E0AtanDown ^ 2)) * q11EdgeS005G021082E0AtanH1)) = N3.frac (944832190342827915605447404458544290197837163688039990701882841496836924296383221310024868387067251972298844254412677) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (944832190342827915605447404458544290197837163688039990701882841496836924296383221310024868387067251972298844254412677 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (944832190342827915605447404458544290197837163688039990701882841496836924296383221310024868387067251972298844254412677 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G021082E0AtanDown ^ 2)) * q11EdgeS005G021082E0AtanH1)) = q11EdgeS005G021082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082E0AtanDown ^ 2) 0 5 q11EdgeS005G021082E0AtanH1 q11EdgeS005G021082E0AtanH0 q11EdgeS005G021082E0AtanH1_exact hBridge33
theorem q11EdgeS005G021082E0AtanP0_exact : (q11EdgeS005G021082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G021082E0AtanP0 := by
  have hBridge1 : q11EdgeS005G021082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G021082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d9d3cd3d423df4a5 : q11EdgeS005G021082E0AtanP1 = N3.frac (788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G021082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082E0AtanP1_exact : (q11EdgeS005G021082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G021082E0AtanP1 := by
  have hBridge1 : q11EdgeS005G021082E0AtanP1 = N3.frac (788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d9d3cd3d423df4a5
  have hBridge2 : q11EdgeS005G021082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082E0AtanDown = N3.frac (-28084603149) (274877906944) := by simp only [q11EdgeS005G021082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28084603149 : Int) * (-28084603149 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (788744934036820716201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G021082E0AtanDown * q11EdgeS005G021082E0AtanDown) = N3.frac (788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082E0AtanDown ^ 2) = (q11EdgeS005G021082E0AtanDown * q11EdgeS005G021082E0AtanDown) := pow_two q11EdgeS005G021082E0AtanDown
  have hBridge10 : (q11EdgeS005G021082E0AtanDown ^ 2) = N3.frac (788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (788744934036820716201 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (788744934036820716201 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082E0AtanP0 * (q11EdgeS005G021082E0AtanDown ^ 2)) = N3.frac (788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (788744934036820716201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (788744934036820716201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082E0AtanP0 * (q11EdgeS005G021082E0AtanDown ^ 2)) = q11EdgeS005G021082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082E0AtanDown ^ 2) 0 q11EdgeS005G021082E0AtanP0 q11EdgeS005G021082E0AtanP1 q11EdgeS005G021082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3b6c8642e0f0b915 : q11EdgeS005G021082E0AtanP2 = N3.frac (622118570968748662740936716609554583872401) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G021082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082E0AtanP2_exact : (q11EdgeS005G021082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G021082E0AtanP2 := by
  have hBridge1 : q11EdgeS005G021082E0AtanP2 = N3.frac (622118570968748662740936716609554583872401) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3b6c8642e0f0b915
  have hBridge2 : q11EdgeS005G021082E0AtanP1 = N3.frac (788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d9d3cd3d423df4a5
  have hBridge3 : q11EdgeS005G021082E0AtanDown = N3.frac (-28084603149) (274877906944) := by simp only [q11EdgeS005G021082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28084603149 : Int) * (-28084603149 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (788744934036820716201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G021082E0AtanDown * q11EdgeS005G021082E0AtanDown) = N3.frac (788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082E0AtanDown ^ 2) = (q11EdgeS005G021082E0AtanDown * q11EdgeS005G021082E0AtanDown) := pow_two q11EdgeS005G021082E0AtanDown
  have hBridge10 : (q11EdgeS005G021082E0AtanDown ^ 2) = N3.frac (788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (788744934036820716201 : Int) * (788744934036820716201 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (622118570968748662740936716609554583872401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082E0AtanP1 * (q11EdgeS005G021082E0AtanDown ^ 2)) = N3.frac (622118570968748662740936716609554583872401) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (622118570968748662740936716609554583872401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (622118570968748662740936716609554583872401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082E0AtanP1 * (q11EdgeS005G021082E0AtanDown ^ 2)) = q11EdgeS005G021082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082E0AtanDown ^ 2) 1 q11EdgeS005G021082E0AtanP1 q11EdgeS005G021082E0AtanP2 q11EdgeS005G021082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a89ac2bdd750a10a : q11EdgeS005G021082E0AtanP3 = N3.frac (490692871221826831401200361791262127653015563424318328817468601) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G021082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082E0AtanP3_exact : (q11EdgeS005G021082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G021082E0AtanP3 := by
  have hBridge1 : q11EdgeS005G021082E0AtanP3 = N3.frac (490692871221826831401200361791262127653015563424318328817468601) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a89ac2bdd750a10a
  have hBridge2 : q11EdgeS005G021082E0AtanP2 = N3.frac (622118570968748662740936716609554583872401) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3b6c8642e0f0b915
  have hBridge3 : q11EdgeS005G021082E0AtanDown = N3.frac (-28084603149) (274877906944) := by simp only [q11EdgeS005G021082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28084603149 : Int) * (-28084603149 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (788744934036820716201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G021082E0AtanDown * q11EdgeS005G021082E0AtanDown) = N3.frac (788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082E0AtanDown ^ 2) = (q11EdgeS005G021082E0AtanDown * q11EdgeS005G021082E0AtanDown) := pow_two q11EdgeS005G021082E0AtanDown
  have hBridge10 : (q11EdgeS005G021082E0AtanDown ^ 2) = N3.frac (788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (622118570968748662740936716609554583872401 : Int) * (788744934036820716201 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (490692871221826831401200361791262127653015563424318328817468601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082E0AtanP2 * (q11EdgeS005G021082E0AtanDown ^ 2)) = N3.frac (490692871221826831401200361791262127653015563424318328817468601) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (490692871221826831401200361791262127653015563424318328817468601 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (490692871221826831401200361791262127653015563424318328817468601 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082E0AtanP2 * (q11EdgeS005G021082E0AtanDown ^ 2)) = q11EdgeS005G021082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082E0AtanDown ^ 2) 2 q11EdgeS005G021082E0AtanP2 q11EdgeS005G021082E0AtanP3 q11EdgeS005G021082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a80257bb4ca1bf7d : q11EdgeS005G021082E0AtanP4 = N3.frac (387031516344197966446081632757615842344631922277997894520807510670087945288649504801) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G021082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082E0AtanP4_exact : (q11EdgeS005G021082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G021082E0AtanP4 := by
  have hBridge1 : q11EdgeS005G021082E0AtanP4 = N3.frac (387031516344197966446081632757615842344631922277997894520807510670087945288649504801) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a80257bb4ca1bf7d
  have hBridge2 : q11EdgeS005G021082E0AtanP3 = N3.frac (490692871221826831401200361791262127653015563424318328817468601) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a89ac2bdd750a10a
  have hBridge3 : q11EdgeS005G021082E0AtanDown = N3.frac (-28084603149) (274877906944) := by simp only [q11EdgeS005G021082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28084603149 : Int) * (-28084603149 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (788744934036820716201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G021082E0AtanDown * q11EdgeS005G021082E0AtanDown) = N3.frac (788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082E0AtanDown ^ 2) = (q11EdgeS005G021082E0AtanDown * q11EdgeS005G021082E0AtanDown) := pow_two q11EdgeS005G021082E0AtanDown
  have hBridge10 : (q11EdgeS005G021082E0AtanDown ^ 2) = N3.frac (788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (490692871221826831401200361791262127653015563424318328817468601 : Int) * (788744934036820716201 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (387031516344197966446081632757615842344631922277997894520807510670087945288649504801 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082E0AtanP3 * (q11EdgeS005G021082E0AtanDown ^ 2)) = N3.frac (387031516344197966446081632757615842344631922277997894520807510670087945288649504801) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (387031516344197966446081632757615842344631922277997894520807510670087945288649504801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (387031516344197966446081632757615842344631922277997894520807510670087945288649504801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082E0AtanP3 * (q11EdgeS005G021082E0AtanDown ^ 2)) = q11EdgeS005G021082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082E0AtanDown ^ 2) 3 q11EdgeS005G021082E0AtanP3 q11EdgeS005G021082E0AtanP4 q11EdgeS005G021082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7ab3ba13931c7512 : q11EdgeS005G021082E0AtanP5 = N3.frac (305269147829075123951601278343490437935717988743805829411956531530808998420624052186582006576836807981001) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G021082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082E0AtanP5_exact : (q11EdgeS005G021082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G021082E0AtanP5 := by
  have hBridge1 : q11EdgeS005G021082E0AtanP5 = N3.frac (305269147829075123951601278343490437935717988743805829411956531530808998420624052186582006576836807981001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7ab3ba13931c7512
  have hBridge2 : q11EdgeS005G021082E0AtanP4 = N3.frac (387031516344197966446081632757615842344631922277997894520807510670087945288649504801) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a80257bb4ca1bf7d
  have hBridge3 : q11EdgeS005G021082E0AtanDown = N3.frac (-28084603149) (274877906944) := by simp only [q11EdgeS005G021082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28084603149 : Int) * (-28084603149 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (788744934036820716201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G021082E0AtanDown * q11EdgeS005G021082E0AtanDown) = N3.frac (788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082E0AtanDown ^ 2) = (q11EdgeS005G021082E0AtanDown * q11EdgeS005G021082E0AtanDown) := pow_two q11EdgeS005G021082E0AtanDown
  have hBridge10 : (q11EdgeS005G021082E0AtanDown ^ 2) = N3.frac (788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (387031516344197966446081632757615842344631922277997894520807510670087945288649504801 : Int) * (788744934036820716201 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (305269147829075123951601278343490437935717988743805829411956531530808998420624052186582006576836807981001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082E0AtanP4 * (q11EdgeS005G021082E0AtanDown ^ 2)) = N3.frac (305269147829075123951601278343490437935717988743805829411956531530808998420624052186582006576836807981001) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (305269147829075123951601278343490437935717988743805829411956531530808998420624052186582006576836807981001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (305269147829075123951601278343490437935717988743805829411956531530808998420624052186582006576836807981001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082E0AtanP4 * (q11EdgeS005G021082E0AtanDown ^ 2)) = q11EdgeS005G021082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082E0AtanDown ^ 2) 4 q11EdgeS005G021082E0AtanP4 q11EdgeS005G021082E0AtanP5 q11EdgeS005G021082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_610eba0c402585bd : q11EdgeS005G021082E0AtanP6 = N3.frac (240779493867920330579383059876682803128633450085334148173055100214563932589525448499501035913911463604124130605893169620897201) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G021082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082E0AtanP6_exact : (q11EdgeS005G021082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G021082E0AtanP6 := by
  have hBridge1 : q11EdgeS005G021082E0AtanP6 = N3.frac (240779493867920330579383059876682803128633450085334148173055100214563932589525448499501035913911463604124130605893169620897201) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_610eba0c402585bd
  have hBridge2 : q11EdgeS005G021082E0AtanP5 = N3.frac (305269147829075123951601278343490437935717988743805829411956531530808998420624052186582006576836807981001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7ab3ba13931c7512
  have hBridge3 : q11EdgeS005G021082E0AtanDown = N3.frac (-28084603149) (274877906944) := by simp only [q11EdgeS005G021082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28084603149 : Int) * (-28084603149 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (788744934036820716201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G021082E0AtanDown * q11EdgeS005G021082E0AtanDown) = N3.frac (788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082E0AtanDown ^ 2) = (q11EdgeS005G021082E0AtanDown * q11EdgeS005G021082E0AtanDown) := pow_two q11EdgeS005G021082E0AtanDown
  have hBridge10 : (q11EdgeS005G021082E0AtanDown ^ 2) = N3.frac (788744934036820716201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (305269147829075123951601278343490437935717988743805829411956531530808998420624052186582006576836807981001 : Int) * (788744934036820716201 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (240779493867920330579383059876682803128633450085334148173055100214563932589525448499501035913911463604124130605893169620897201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082E0AtanP5 * (q11EdgeS005G021082E0AtanDown ^ 2)) = N3.frac (240779493867920330579383059876682803128633450085334148173055100214563932589525448499501035913911463604124130605893169620897201) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (240779493867920330579383059876682803128633450085334148173055100214563932589525448499501035913911463604124130605893169620897201 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (240779493867920330579383059876682803128633450085334148173055100214563932589525448499501035913911463604124130605893169620897201 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082E0AtanP5 * (q11EdgeS005G021082E0AtanDown ^ 2)) = q11EdgeS005G021082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082E0AtanDown ^ 2) 5 q11EdgeS005G021082E0AtanP5 q11EdgeS005G021082E0AtanP6 q11EdgeS005G021082E0AtanP5_exact hBridge19
def q11EdgeS005G021082E0AtanSeries : QI := ⟨((-26064295781612338907682772303915256663159561806263625996174404004956289618954450077758310018681687404628602709315668722692163052885973969210995346056829 : Rat) / (5005 * 2 ^ 494)), ((-26064295781374311036186996336174668696908900938938063759664905635389819052137291632336239876077626449692989382007839712516436981736394832303411887266179 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS005G021082E0AtanShifted : QI := ⟨((8833366948371978364985028631200528685751895302404098261213328182034663512357419410742931290481581901712811522270509771176531011016480287372333019571468136176744735763 : Rat) / (477313995361328125 * 2 ^ 494)), ((1766673389678935694354575713396472389370705218867723092269143268063072688851721823236170049941657495716850273256492114485310331734569751190243546206630376190667847881 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS005G021082E0AtanPositive : QI := ⟨((8833366948371978364985028631200528685751895302404098261213328182034663512357419410742931290481581901712811522270509771176531011016480287372333019571468136176744735763 : Rat) / (477313995361328125 * 2 ^ 494)), ((1766673389678935694354575713396472389370705218867723092269143268063072688851721823236170049941657495716850273256492114485310331734569751190243546206630376190667847881 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS005G021082E0AtanValue : QI := ⟨((99458998225 : Rat) / 274877906944), ((198917996451 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_66239883a79c5756 : q11EdgeS005G021082E0AtanSeries.lo = N3.frac (-26064295781612338907682772303915256663159561806263625996174404004956289618954450077758310018681687404628602709315668722692163052885973969210995346056829) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G021082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e6b195acba17fd43 : q11EdgeS005G021082E0AtanSeries.hi = N3.frac (-26064295781374311036186996336174668696908900938938063759664905635389819052137291632336239876077626449692989382007839712516436981736394832303411887266179) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G021082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082E0AtanSeries_exact : atser q11EdgeS005G021082E0AtanRatio = q11EdgeS005G021082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G021082E0AtanRatio q11EdgeS005G021082E0AtanDown q11EdgeS005G021082E0AtanUp q11EdgeS005G021082E0AtanH0 q11EdgeS005G021082E0AtanP6 q11EdgeS005G021082E0AtanSeries
    q11EdgeS005G021082E0AtanDown_exact q11EdgeS005G021082E0AtanUp_exact q11EdgeS005G021082E0AtanH0_exact q11EdgeS005G021082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082E0AtanDown = N3.frac (-28084603149) (274877906944) := by simp only [q11EdgeS005G021082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G021082E0AtanUp = N3.frac (-112338412595) (1099511627776) := by simp only [q11EdgeS005G021082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G021082E0AtanH0 = N3.frac (944832190342827915605447404458544290197837163688039990701882841496836924296383221310024868387067251972298844254412677) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_01fb99b44e620b47
  have hBridge7 : q11EdgeS005G021082E0AtanP6 = N3.frac (240779493867920330579383059876682803128633450085334148173055100214563932589525448499501035913911463604124130605893169620897201) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_610eba0c402585bd
  have hInt8 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-28084603149 : Int) * 1 < (0 : Int) * 274877906944 := by decide +kernel
  have hBridge11 : q11EdgeS005G021082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-28084603149 : Int) * (944832190342827915605447404458544290197837163688039990701882841496836924296383221310024868387067251972298844254412677 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (-26535237108178752268177854416810309612446147440302356376504029570531134157633678826514288323971739495616000582116538825619719873 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G021082E0AtanDown * q11EdgeS005G021082E0AtanH0) = N3.frac (-26535237108178752268177854416810309612446147440302356376504029570531134157633678826514288323971739495616000582116538825619719873) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G021082E0AtanDown) = N3.frac (28084603149) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-28084603149) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (28084603149 : Int) * (240779493867920330579383059876682803128633450085334148173055100214563932589525448499501035913911463604124130605893169620897201 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (6762196531697621506270862477889941404420566044333309736498215864436452796865610135344724118156599983643583447801154589492640667409885949 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G021082E0AtanDown) * q11EdgeS005G021082E0AtanP6) = N3.frac (6762196531697621506270862477889941404420566044333309736498215864436452796865610135344724118156599983643583447801154589492640667409885949) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (6762196531697621506270862477889941404420566044333309736498215864436452796865610135344724118156599983643583447801154589492640667409885949 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (6762196531697621506270862477889941404420566044333309736498215864436452796865610135344724118156599983643583447801154589492640667409885949 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G021082E0AtanDown) * q11EdgeS005G021082E0AtanP6) / (13 : Rat)) = N3.frac (6762196531697621506270862477889941404420566044333309736498215864436452796865610135344724118156599983643583447801154589492640667409885949) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-26535237108178752268177854416810309612446147440302356376504029570531134157633678826514288323971739495616000582116538825619719873 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (6762196531697621506270862477889941404420566044333309736498215864436452796865610135344724118156599983643583447801154589492640667409885949 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-26064295781612338907682772303915256663159561806263625996174404004956289618954450077758310018681687404628602709315668722692163052885973969210995346056829 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G021082E0AtanDown * q11EdgeS005G021082E0AtanH0) - (((-q11EdgeS005G021082E0AtanDown) * q11EdgeS005G021082E0AtanP6) / (13 : Rat))) = N3.frac (-26064295781612338907682772303915256663159561806263625996174404004956289618954450077758310018681687404628602709315668722692163052885973969210995346056829) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-26535237108178752268177854416810309612446147440302356376504029570531134157633678826514288323971739495616000582116538825619719873 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (6762196531697621506270862477889941404420566044333309736498215864436452796865610135344724118156599983643583447801154589492640667409885949 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-26064295781607132016353365135355428099051586551382222160320267356459185992738834009104723498877471967057622127328263163437356163852064635897089733876099 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G021082E0AtanDown * q11EdgeS005G021082E0AtanH0) + (((-q11EdgeS005G021082E0AtanDown) * q11EdgeS005G021082E0AtanP6) / (13 : Rat))) = N3.frac (-26064295781607132016353365135355428099051586551382222160320267356459185992738834009104723498877471967057622127328263163437356163852064635897089733876099) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-112338412595 : Int) * 274877906944 - (-28084603149 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge44 : (q11EdgeS005G021082E0AtanUp - q11EdgeS005G021082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-26064295781607132016353365135355428099051586551382222160320267356459185992738834009104723498877471967057622127328263163437356163852064635897089733876099 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-26064295781374311036186996336174668696908900938938063759664905635389819052137291632336239876077626449692989382007839712516436981736394832303411887266179 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G021082E0AtanDown * q11EdgeS005G021082E0AtanH0) + (((-q11EdgeS005G021082E0AtanDown) * q11EdgeS005G021082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G021082E0AtanUp - q11EdgeS005G021082E0AtanDown)) = N3.frac (-26064295781374311036186996336174668696908900938938063759664905635389819052137291632336239876077626449692989382007839712516436981736394832303411887266179) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G021082E0AtanSeries.lo = N3.frac (-26064295781612338907682772303915256663159561806263625996174404004956289618954450077758310018681687404628602709315668722692163052885973969210995346056829) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_66239883a79c5756
  have hBridge53 : q11EdgeS005G021082E0AtanSeries.hi = N3.frac (-26064295781374311036186996336174668696908900938938063759664905635389819052137291632336239876077626449692989382007839712516436981736394832303411887266179) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e6b195acba17fd43
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-26064295781612338907682772303915256663159561806263625996174404004956289618954450077758310018681687404628602709315668722692163052885973969210995346056829 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-26064295781612338907682772303915256663159561806263625996174404004956289618954450077758310018681687404628602709315668722692163052885973969210995346056829 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G021082E0AtanDown * q11EdgeS005G021082E0AtanH0) - (((-q11EdgeS005G021082E0AtanDown) * q11EdgeS005G021082E0AtanP6) / (13 : Rat))) = q11EdgeS005G021082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-26064295781374311036186996336174668696908900938938063759664905635389819052137291632336239876077626449692989382007839712516436981736394832303411887266179 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-26064295781374311036186996336174668696908900938938063759664905635389819052137291632336239876077626449692989382007839712516436981736394832303411887266179 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G021082E0AtanDown * q11EdgeS005G021082E0AtanH0) + (((-q11EdgeS005G021082E0AtanDown) * q11EdgeS005G021082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G021082E0AtanUp - q11EdgeS005G021082E0AtanDown)) = q11EdgeS005G021082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_58531bf5cfbc104f : q11EdgeS005G021082E0AtanShifted.lo = N3.frac (8833366948371978364985028631200528685751895302404098261213328182034663512357419410742931290481581901712811522270509771176531011016480287372333019571468136176744735763) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G021082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1459808a1481f872 : q11EdgeS005G021082E0AtanShifted.hi = N3.frac (1766673389678935694354575713396472389370705218867723092269143268063072688851721823236170049941657495716850273256492114485310331734569751190243546206630376190667847881) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G021082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082E0AtanShifted_exact : atanS q11EdgeS005G021082E0AtanReduced = q11EdgeS005G021082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G021082E0AtanReduced q11EdgeS005G021082E0AtanRatio q11EdgeS005G021082E0AtanIndex q11EdgeS005G021082E0AtanSeries q11EdgeS005G021082E0AtanShifted
    q11EdgeS005G021082E0AtanIndex_exact q11EdgeS005G021082E0AtanRatio_exact q11EdgeS005G021082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G021082E0AtanSeries.lo = N3.frac (-26064295781612338907682772303915256663159561806263625996174404004956289618954450077758310018681687404628602709315668722692163052885973969210995346056829) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_66239883a79c5756
  have hBridge9 : q11EdgeS005G021082E0AtanSeries.hi = N3.frac (-26064295781374311036186996336174668696908900938938063759664905635389819052137291632336239876077626449692989382007839712516436981736394832303411887266179) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e6b195acba17fd43
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-26064295781612338907682772303915256663159561806263625996174404004956289618954450077758310018681687404628602709315668722692163052885973969210995346056829 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (8833366948371978364985028631200528685751895302404098261213328182034663512357419410742931290481581901712811522270509771176531011016480287372333019571468136176744735763 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G021082E0AtanSeries.lo) = N3.frac (8833366948371978364985028631200528685751895302404098261213328182034663512357419410742931290481581901712811522270509771176531011016480287372333019571468136176744735763) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-26064295781374311036186996336174668696908900938938063759664905635389819052137291632336239876077626449692989382007839712516436981736394832303411887266179 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (1766673389678935694354575713396472389370705218867723092269143268063072688851721823236170049941657495716850273256492114485310331734569751190243546206630376190667847881 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G021082E0AtanSeries.hi) = N3.frac (1766673389678935694354575713396472389370705218867723092269143268063072688851721823236170049941657495716850273256492114485310331734569751190243546206630376190667847881) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G021082E0AtanShifted.lo = N3.frac (8833366948371978364985028631200528685751895302404098261213328182034663512357419410742931290481581901712811522270509771176531011016480287372333019571468136176744735763) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_58531bf5cfbc104f
  have hBridge21 : q11EdgeS005G021082E0AtanShifted.hi = N3.frac (1766673389678935694354575713396472389370705218867723092269143268063072688851721823236170049941657495716850273256492114485310331734569751190243546206630376190667847881) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1459808a1481f872
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (8833366948371978364985028631200528685751895302404098261213328182034663512357419410742931290481581901712811522270509771176531011016480287372333019571468136176744735763 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (8833366948371978364985028631200528685751895302404098261213328182034663512357419410742931290481581901712811522270509771176531011016480287372333019571468136176744735763 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G021082E0AtanSeries.lo) = q11EdgeS005G021082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (1766673389678935694354575713396472389370705218867723092269143268063072688851721823236170049941657495716850273256492114485310331734569751190243546206630376190667847881 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (1766673389678935694354575713396472389370705218867723092269143268063072688851721823236170049941657495716850273256492114485310331734569751190243546206630376190667847881 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G021082E0AtanSeries.hi) = q11EdgeS005G021082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G021082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1ae2d98cce7ff4fb : q11EdgeS005G021082E0AtanPositive.lo = N3.frac (8833366948371978364985028631200528685751895302404098261213328182034663512357419410742931290481581901712811522270509771176531011016480287372333019571468136176744735763) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G021082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_87f424d29ddcdcf8 : q11EdgeS005G021082E0AtanPositive.hi = N3.frac (1766673389678935694354575713396472389370705218867723092269143268063072688851721823236170049941657495716850273256492114485310331734569751190243546206630376190667847881) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G021082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082E0AtanPositive_exact : atanP q11EdgeS005G021082E0AtanMagnitude = q11EdgeS005G021082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G021082E0AtanMagnitude q11EdgeS005G021082E0AtanReduced q11EdgeS005G021082E0AtanShifted q11EdgeS005G021082E0AtanPositive
    q11EdgeS005G021082E0AtanReduced_exact q11EdgeS005G021082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082E0AtanMagnitude = N3.frac (8879353122570142739161) (23459739352850000000000) := by simp only [q11EdgeS005G021082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (8879353122570142739161 : Int) * 1 ≤ (1 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G021082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082E0AtanShifted.lo = N3.frac (8833366948371978364985028631200528685751895302404098261213328182034663512357419410742931290481581901712811522270509771176531011016480287372333019571468136176744735763) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_58531bf5cfbc104f
  have hBridge10 : q11EdgeS005G021082E0AtanShifted.hi = N3.frac (1766673389678935694354575713396472389370705218867723092269143268063072688851721823236170049941657495716850273256492114485310331734569751190243546206630376190667847881) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1459808a1481f872
  have hBridge11 : q11EdgeS005G021082E0AtanPositive.lo = N3.frac (8833366948371978364985028631200528685751895302404098261213328182034663512357419410742931290481581901712811522270509771176531011016480287372333019571468136176744735763) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1ae2d98cce7ff4fb
  have hBridge12 : q11EdgeS005G021082E0AtanPositive.hi = N3.frac (1766673389678935694354575713396472389370705218867723092269143268063072688851721823236170049941657495716850273256492114485310331734569751190243546206630376190667847881) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_87f424d29ddcdcf8
  have hInt13 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (8833366948371978364985028631200528685751895302404098261213328182034663512357419410742931290481581901712811522270509771176531011016480287372333019571468136176744735763 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (8833366948371978364985028631200528685751895302404098261213328182034663512357419410742931290481581901712811522270509771176531011016480287372333019571468136176744735763 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G021082E0AtanShifted.lo = q11EdgeS005G021082E0AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt19 : (1766673389678935694354575713396472389370705218867723092269143268063072688851721823236170049941657495716850273256492114485310331734569751190243546206630376190667847881 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (1766673389678935694354575713396472389370705218867723092269143268063072688851721823236170049941657495716850273256492114485310331734569751190243546206630376190667847881 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G021082E0AtanShifted.hi = q11EdgeS005G021082E0AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G021082E0AtanValue_exact : atanI q11EdgeS005G021082E0AtanArgument = q11EdgeS005G021082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G021082E0AtanArgument q11EdgeS005G021082E0AtanMagnitude q11EdgeS005G021082E0AtanPositive q11EdgeS005G021082E0AtanValue
    q11EdgeS005G021082E0AtanMagnitude_exact q11EdgeS005G021082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082E0AtanArgument = N3.frac (8879353122570142739161) (23459739352850000000000) := by simp only [q11EdgeS005G021082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 23459739352850000000000 ≤ (8879353122570142739161 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G021082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082E0AtanPositive.lo = N3.frac (8833366948371978364985028631200528685751895302404098261213328182034663512357419410742931290481581901712811522270509771176531011016480287372333019571468136176744735763) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1ae2d98cce7ff4fb
  have hBridge10 : q11EdgeS005G021082E0AtanPositive.hi = N3.frac (1766673389678935694354575713396472389370705218867723092269143268063072688851721823236170049941657495716850273256492114485310331734569751190243546206630376190667847881) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_87f424d29ddcdcf8
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (397835992900 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) ≤ (8833366948371978364985028631200528685751895302404098261213328182034663512357419410742931290481581901712811522270509771176531011016480287372333019571468136176744735763 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12836400085576239541286346177216832500919841400115327601408321857399937452073795306892051171313010836233869388006330501678138059746704750932679573809437655615131353088 rfl
  have hInt13 : (8833366948371978364985028631200528685751895302404098261213328182034663512357419410742931290481581901712811522270509771176531011016480287372333019571468136176744735763 : Int) * 1099511627776 < ((397835992900 : Int)+1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11576649124316793455690050908900038374504742512444329601794929053420352474165153019205030150300703719476964659279044728933919937557729417751667818190562344384868646911 rfl
  have hBridge14 : (rdn q11EdgeS005G021082E0AtanPositive.lo) = N3.frac (397835992900) 1099511627776 := root129_rdn_cert (397835992900 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((397835992902 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (1766673389678935694354575713396472389370705218867723092269143268063072688851721823236170049941657495716850273256492114485310331734569751190243546206630376190667847881 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2676476448136223227002101042874491326716047241157547401536837319173818188571016150824358577102643330993317444071722625865906888490421828824862130968439564185062342655 rfl
  have hInt17 : (1766673389678935694354575713396472389370705218867723092269143268063072688851721823236170049941657495716850273256492114485310331734569751190243546206630376190667847881 : Int) * 1099511627776 ≤ (397835992902 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2206133393842383372393178374348882848368869541354384039103812862990239796676773514395057687220099580148849365385352420256504710970465004912007347431560435814937657344 rfl
  have hBridge18 : (rup q11EdgeS005G021082E0AtanPositive.hi) = N3.frac (397835992902) 1099511627776 := root129_rup_cert (397835992902 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G021082E0AtanValue.lo = N3.frac (99458998225) (274877906944) := by simp only [q11EdgeS005G021082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G021082E0AtanValue.hi = N3.frac (198917996451) (549755813888) := by simp only [q11EdgeS005G021082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (397835992900 : Int) * 274877906944 = (99458998225 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G021082E0AtanPositive.lo) = q11EdgeS005G021082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (397835992902 : Int) * 549755813888 = (198917996451 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G021082E0AtanPositive.hi) = q11EdgeS005G021082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G021082E0 : EV := ⟨⟨((-14931672841 : Rat) / 549755813888), ((-29863345679 : Rat) / 1099511627776)⟩, ⟨((-4875283119 : Rat) / 137438953472), ((-39002264951 : Rat) / 1099511627776)⟩, ⟨((99458998225 : Rat) / 274877906944), ((198917996451 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G021082E0AtU_exact : edge q11EdgeS005G021082E0U q11EdgeS005G021082Y = q11EdgeS005G021082E0 := by
  refine q11Edge082_exact q11EdgeS005G021082E0U q11EdgeS005G021082Y q11EdgeS005G021082E0LogArgument q11EdgeS005G021082E0AtanArgument q11EdgeS005G021082E0LogValue q11EdgeS005G021082E0AtanValue q11EdgeS005G021082E0
    q11EdgeS005G021082E0LogArgument_exact q11EdgeS005G021082E0AtanArgument_exact q11EdgeS005G021082E0LogValue_exact q11EdgeS005G021082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082E0U = N3.frac (8879353122570142739161) (25989659636683470445000) := by simp only [q11EdgeS005G021082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 25989659636683470445000 ≤ (8879353122570142739161 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G021082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (5197931927336694089 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 5197931927336694089 ≤ (4691947870570000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G021082E0LogValue.lo = N3.frac (-4875283119) (68719476736) := by simp only [q11EdgeS005G021082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G021082E0LogValue.hi = N3.frac (-39002264951) (549755813888) := by simp only [q11EdgeS005G021082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-4875283119 : Int) * (137438953472 : Int) = (-4875283119 : Int) * 2 * 68719476736 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082E0LogValue.lo) = N3.frac (-4875283119) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-39002264951 : Int) * (1099511627776 : Int) = (-39002264951 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082E0LogValue.hi) = N3.frac (-39002264951) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G021082E0AtanValue.lo = N3.frac (99458998225) (274877906944) := by simp only [q11EdgeS005G021082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G021082E0AtanValue.hi = N3.frac (198917996451) (549755813888) := by simp only [q11EdgeS005G021082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-4875283119 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-142314236591 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082E0LogValue.lo) - (1 : Rat)) = N3.frac (-142314236591) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (3571991621559255918881842135040000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (8879353122570142739161 : Int) * (-142314236591 : Int) * (3571991621559255918881842135040000 : Int) = (-1263658361060481915773599354840151 : Int) * 25989659636683470445000 * 137438953472 := by decide +kernel
  have hBridge47 : (q11EdgeS005G021082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082E0LogValue.lo) - (1 : Rat))) = N3.frac (-1263658361060481915773599354840151) (3571991621559255918881842135040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (272255458960309140158676992 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (4691947870570000000 : Int) * (99458998225 : Int) * (272255458960309140158676992 : Int) = (88920814582853307876953125 : Int) * 5197931927336694089 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G021082Y * q11EdgeS005G021082E0AtanValue.lo) = N3.frac (88920814582853307876953125) (272255458960309140158676992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3571991621559255918881842135040000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (272255458960309140158676992 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (3571991621559255918881842135040000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-1263658361060481915773599354840151 : Int) * 272255458960309140158676992 + (88920814582853307876953125 : Int) * 3571991621559255918881842135040000) * (3571991621559255918881842135040000 : Int) = (-97017273733446516427974354840151 : Int) * 3571991621559255918881842135040000 * 272255458960309140158676992 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G021082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082E0AtanValue.lo)) = N3.frac (-97017273733446516427974354840151) (3571991621559255918881842135040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-39002264951 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1138513892727 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082E0LogValue.hi) - (1 : Rat)) = N3.frac (-1138513892727) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (28575932972474047351054737080320000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (8879353122570142739161 : Int) * (-1138513892727 : Int) * (28575932972474047351054737080320000 : Int) = (-10109266888474975973066224695982047 : Int) * 25989659636683470445000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G021082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082E0LogValue.hi) - (1 : Rat))) = N3.frac (-10109266888474975973066224695982047) (28575932972474047351054737080320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (22324947634745349493011513344 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (4691947870570000000 : Int) * (198917996451 : Int) * (22324947634745349493011513344 : Int) = (7291506795830627088648984375 : Int) * 5197931927336694089 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G021082Y * q11EdgeS005G021082E0AtanValue.hi) = N3.frac (7291506795830627088648984375) (22324947634745349493011513344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (28575932972474047351054737080320000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (22324947634745349493011513344 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (28575932972474047351054737080320000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-10109266888474975973066224695982047 : Int) * 22324947634745349493011513344 + (7291506795830627088648984375 : Int) * 28575932972474047351054737080320000) * (28575932972474047351054737080320000 : Int) = (-776138189811773299595524695982047 : Int) * 28575932972474047351054737080320000 * 22324947634745349493011513344 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G021082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082E0AtanValue.hi)) = N3.frac (-776138189811773299595524695982047) (28575932972474047351054737080320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3571991621559255918881842135040000 : Nat) := by decide +kernel
  have hInt79 : (-29863345682 : Int) * 3571991621559255918881842135040000 ≤ (-97017273733446516427974354840151 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-97017273733446516427974354840151 : Int) * 1099511627776 < ((-29863345682 : Int)+1) * 3571991621559255918881842135040000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G021082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082E0AtanValue.lo))) = N3.frac (-29863345682) 1099511627776 := root129_rdn_cert (-29863345682 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (28575932972474047351054737080320000 : Nat) := by decide +kernel
  have hInt83 : ((-29863345679 : Int)-1) * 28575932972474047351054737080320000 < (-776138189811773299595524695982047 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-776138189811773299595524695982047 : Int) * 1099511627776 ≤ (-29863345679 : Int) * 28575932972474047351054737080320000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G021082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082E0AtanValue.hi))) = N3.frac (-29863345679) 1099511627776 := root129_rup_cert (-29863345679 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G021082E0.g.lo = N3.frac (-14931672841) (549755813888) := by simp only [q11EdgeS005G021082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-29863345682 : Int) * 549755813888 = (-14931672841 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G021082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082E0AtanValue.lo))) = q11EdgeS005G021082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G021082E0.g.hi = N3.frac (-29863345679) (1099511627776) := by simp only [q11EdgeS005G021082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-29863345679 : Int) * 1099511627776 = (-29863345679 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G021082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082E0AtanValue.hi))) = q11EdgeS005G021082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G021082E0.l.lo = N3.frac (-4875283119) (137438953472) := by simp only [q11EdgeS005G021082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-4875283119 : Int) * 137438953472 = (-4875283119 : Int) * 137438953472 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082E0LogValue.lo) = q11EdgeS005G021082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G021082E0.l.hi = N3.frac (-39002264951) (1099511627776) := by simp only [q11EdgeS005G021082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-39002264951 : Int) * 1099511627776 = (-39002264951 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082E0LogValue.hi) = q11EdgeS005G021082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G021082E0.a.lo = N3.frac (99458998225) (274877906944) := by simp only [q11EdgeS005G021082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (99458998225 : Int) * 274877906944 = (99458998225 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G021082E0AtanValue.lo = q11EdgeS005G021082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G021082E0.a.hi = N3.frac (198917996451) (549755813888) := by simp only [q11EdgeS005G021082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (198917996451 : Int) * 549755813888 = (198917996451 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G021082E0AtanValue.hi = q11EdgeS005G021082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G021082E0_exact : edge (q11EdgeS005G021082X) q11EdgeS005G021082Y = q11EdgeS005G021082E0 := by
  rw [q11EdgeS005G021082E0U_exact]
  exact q11EdgeS005G021082E0AtU_exact

end Li2Lean.P0.Q11Data
end
