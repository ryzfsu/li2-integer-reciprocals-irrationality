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

def q11EdgeS005G021082P04U : Rat := ((-10612891604942460094589 : Rat) / 25989659636683470445000)
def q11EdgeS005G021082P04LogArgument : Rat := ((662992838721917083269948018891404706827078921 : Rat) / 675462408030653980970098047889188498025000000)
def q11EdgeS005G021082P04AtanArgument : Rat := ((-10612891604942460094589 : Rat) / 23459739352850000000000)
theorem q11EdgeS005G021082P04U_exact : q11EdgeS005G021082X - pinnedEdge 4 = q11EdgeS005G021082P04U := by
  have hBridge1 : q11EdgeS005G021082X = N3.frac (8879353122570142739161) (25989659636683470445000) := by simp only [q11EdgeS005G021082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((8879353122570142739161 : Int) * 32 - (24 : Int) * 25989659636683470445000) * (25989659636683470445000 : Int) = (-10612891604942460094589 : Int) * 25989659636683470445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G021082X - pinnedEdge 4) = N3.frac (-10612891604942460094589) (25989659636683470445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G021082P04U = N3.frac (-10612891604942460094589) (25989659636683470445000) := by simp only [q11EdgeS005G021082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-10612891604942460094589 : Int) * 25989659636683470445000 = (-10612891604942460094589 : Int) * 25989659636683470445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G021082X - pinnedEdge 4) = q11EdgeS005G021082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G021082P04LogArgument_exact : q11EdgeS005G021082P04U ^ 2 + q11EdgeS005G021082Y ^ 2 = q11EdgeS005G021082P04LogArgument := by
  have hBridge1 : q11EdgeS005G021082P04U = N3.frac (-10612891604942460094589) (25989659636683470445000) := by simp only [q11EdgeS005G021082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-10612891604942460094589 : Int) * (-10612891604942460094589 : Int) * (675462408030653980970098047889188498025000000 : Int) = (112633468218258146466825518891404706827078921 : Int) * 25989659636683470445000 * 25989659636683470445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P04U * q11EdgeS005G021082P04U) = N3.frac (112633468218258146466825518891404706827078921) (675462408030653980970098047889188498025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P04U ^ 2) = (q11EdgeS005G021082P04U * q11EdgeS005G021082P04U) := pow_two q11EdgeS005G021082P04U
  have hBridge8 : (q11EdgeS005G021082P04U ^ 2) = N3.frac (112633468218258146466825518891404706827078921) (675462408030653980970098047889188498025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((112633468218258146466825518891404706827078921 : Int) * 27018496321226159238803921915567539921 + (22014374820146357472124900000000000000 : Int) * 675462408030653980970098047889188498025000000) * (675462408030653980970098047889188498025000000 : Int) = (662992838721917083269948018891404706827078921 : Int) * 675462408030653980970098047889188498025000000 * 27018496321226159238803921915567539921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G021082P04U ^ 2) + (q11EdgeS005G021082Y ^ 2)) = N3.frac (662992838721917083269948018891404706827078921) (675462408030653980970098047889188498025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G021082P04LogArgument = N3.frac (662992838721917083269948018891404706827078921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (662992838721917083269948018891404706827078921 : Int) * 675462408030653980970098047889188498025000000 = (662992838721917083269948018891404706827078921 : Int) * 675462408030653980970098047889188498025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G021082P04U ^ 2) + (q11EdgeS005G021082Y ^ 2)) = q11EdgeS005G021082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G021082P04AtanArgument_exact : q11EdgeS005G021082P04U / q11EdgeS005G021082Y = q11EdgeS005G021082P04AtanArgument := by
  have hBridge1 : q11EdgeS005G021082P04U = N3.frac (-10612891604942460094589) (25989659636683470445000) := by simp only [q11EdgeS005G021082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082Y = N3.frac (4691947870570000000) (5197931927336694089) := by simp only [q11EdgeS005G021082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4691947870570000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-10612891604942460094589 : Int) * 5197931927336694089 * (23459739352850000000000 : Int) = (-10612891604942460094589 : Int) * 25989659636683470445000 * (4691947870570000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P04U / q11EdgeS005G021082Y) = N3.frac (-10612891604942460094589) (23459739352850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G021082P04AtanArgument = N3.frac (-10612891604942460094589) (23459739352850000000000) := by simp only [q11EdgeS005G021082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-10612891604942460094589 : Int) * 23459739352850000000000 = (-10612891604942460094589 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G021082P04U / q11EdgeS005G021082Y) = q11EdgeS005G021082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G021082P04LogK : Int := 0
def q11EdgeS005G021082P04LogDown : Rat := ((1079213775097 : Rat) / 1099511627776)
def q11EdgeS005G021082P04LogUp : Rat := ((539606887549 : Rat) / 549755813888)
def q11EdgeS005G021082P04LogY : Rat := ((-20297852679 : Rat) / 2178725402873)
theorem q11EdgeS005G021082P04LogK_exact : logRed q11EdgeS005G021082P04LogArgument = q11EdgeS005G021082P04LogK := by
  have hBridge1 : q11EdgeS005G021082P04LogArgument = N3.frac (662992838721917083269948018891404706827078921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (675462408030653980970098047889188498025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-192090073451941680909886170921926249080240519 : Int) * 662992838721917083269948018891404706827078921 + (188543939046900674994929768020637613193018995 : Int) * 675462408030653980970098047889188498025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G021082P04LogArgument.num = (662992838721917083269948018891404706827078921 : Int) ∧ q11EdgeS005G021082P04LogArgument.den = (675462408030653980970098047889188498025000000 : Nat) := N3.canonical hInt2 (-192090073451941680909886170921926249080240519) (188543939046900674994929768020637613193018995) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 662992838721917083269948018891404706827078921 := by decide +kernel
  have hInt6 : (662992838721917083269948018891404706827078921 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 662992838721917083269948018891404706827078921 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (662992838721917083269948018891404706827078921 : Int) * 1 * (675462408030653980970098047889188498025000000 : Int) = (662992838721917083269948018891404706827078921 : Int) * 675462408030653980970098047889188498025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082P04LogArgument / pow2z (0 : Int)) = N3.frac (662992838721917083269948018891404706827078921) (675462408030653980970098047889188498025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (662992838721917083269948018891404706827078921 : Int) * 3 ≤ (4 : Int) * 675462408030653980970098047889188498025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G021082P04LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (675462408030653980970098047889188498025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 675462408030653980970098047889188498025000000 ≤ (662992838721917083269948018891404706827078921 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G021082P04LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 148 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G021082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G021082P04LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 662992838721917083269948018891404706827078921 : Int) - (Nat.log2 675462408030653980970098047889188498025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G021082P04LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G021082P04LogDown_exact : rdn (q11EdgeS005G021082P04LogArgument / pow2z q11EdgeS005G021082P04LogK) = q11EdgeS005G021082P04LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G021082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G021082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G021082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P04LogArgument = N3.frac (662992838721917083269948018891404706827078921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (662992838721917083269948018891404706827078921 : Int) * 1 * (675462408030653980970098047889188498025000000 : Int) = (662992838721917083269948018891404706827078921 : Int) * 675462408030653980970098047889188498025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P04LogArgument / pow2z q11EdgeS005G021082P04LogK) = N3.frac (662992838721917083269948018891404706827078921) (675462408030653980970098047889188498025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (675462408030653980970098047889188498025000000 : Nat) := by decide +kernel
  have hInt17 : (1079213775097 : Int) * 675462408030653980970098047889188498025000000 ≤ (662992838721917083269948018891404706827078921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (662992838721917083269948018891404706827078921 : Int) * 1099511627776 < ((1079213775097 : Int)+1) * 675462408030653980970098047889188498025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G021082P04LogArgument / pow2z q11EdgeS005G021082P04LogK)) = N3.frac (1079213775097) 1099511627776 := root129_rdn_cert (1079213775097 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G021082P04LogDown = N3.frac (1079213775097) (1099511627776) := by simp only [q11EdgeS005G021082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1079213775097 : Int) * 1099511627776 = (1079213775097 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G021082P04LogArgument / pow2z q11EdgeS005G021082P04LogK)) = q11EdgeS005G021082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G021082P04LogUp_exact : rup (q11EdgeS005G021082P04LogArgument / pow2z q11EdgeS005G021082P04LogK) = q11EdgeS005G021082P04LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G021082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G021082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G021082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P04LogArgument = N3.frac (662992838721917083269948018891404706827078921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (662992838721917083269948018891404706827078921 : Int) * 1 * (675462408030653980970098047889188498025000000 : Int) = (662992838721917083269948018891404706827078921 : Int) * 675462408030653980970098047889188498025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P04LogArgument / pow2z q11EdgeS005G021082P04LogK) = N3.frac (662992838721917083269948018891404706827078921) (675462408030653980970098047889188498025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (675462408030653980970098047889188498025000000 : Nat) := by decide +kernel
  have hInt17 : ((1079213775098 : Int)-1) * 675462408030653980970098047889188498025000000 < (662992838721917083269948018891404706827078921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (662992838721917083269948018891404706827078921 : Int) * 1099511627776 ≤ (1079213775098 : Int) * 675462408030653980970098047889188498025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G021082P04LogArgument / pow2z q11EdgeS005G021082P04LogK)) = N3.frac (1079213775098) 1099511627776 := root129_rup_cert (1079213775098 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G021082P04LogUp = N3.frac (539606887549) (549755813888) := by simp only [q11EdgeS005G021082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1079213775098 : Int) * 549755813888 = (539606887549 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G021082P04LogArgument / pow2z q11EdgeS005G021082P04LogK)) = q11EdgeS005G021082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G021082P04LogY_exact : logCoordinate q11EdgeS005G021082P04LogDown = q11EdgeS005G021082P04LogY := by
  have hBridge1 : q11EdgeS005G021082P04LogDown = N3.frac (1079213775097) (1099511627776) := by simp only [q11EdgeS005G021082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1079213775097 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-20297852679 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G021082P04LogDown - (1 : Rat)) = N3.frac (-20297852679) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1079213775097 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2178725402873 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G021082P04LogDown + (1 : Rat)) = N3.frac (2178725402873) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2178725402873 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2178725402873 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-20297852679 : Int) * 1099511627776 * (2178725402873 : Int) = (-20297852679 : Int) * 1099511627776 * (2178725402873 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G021082P04LogDown - (1 : Rat)) / (q11EdgeS005G021082P04LogDown + (1 : Rat))) = N3.frac (-20297852679) (2178725402873) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G021082P04LogDown = ((q11EdgeS005G021082P04LogDown - (1 : Rat)) / (q11EdgeS005G021082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G021082P04LogDown = N3.frac (-20297852679) (2178725402873) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G021082P04LogY = N3.frac (-20297852679) (2178725402873) := by simp only [q11EdgeS005G021082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2178725402873 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2178725402873 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-20297852679 : Int) * 2178725402873 = (-20297852679 : Int) * 2178725402873 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G021082P04LogDown = q11EdgeS005G021082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G021082P04LogH0 : Rat := ((927893784970945258900243142082862053611772999232250556978336676478054257070272731125215914249919963891160983412533207523146828 : Rat) / 927866938805558855435670583916478737387959159332616303066296001465524523232217732383207168514042858373319529077898326109834865)
def q11EdgeS005G021082P04LogH1 : Rat := ((195480447194030611030737593869118340473295981488967690526651354025449072578514958734201770295646053729 : Rat) / 586410801138899504076492035371607539764191367961364407277949726053346404778492950999175698188885647555)
def q11EdgeS005G021082P04LogH2 : Rat := ((8236309035700296633757287027865591542094322472060507361905681964093369989728 : Rat) / 41178992052823493744038253928176203982924010625499882476955576623071738645265)
def q11EdgeS005G021082P04LogH3 : Rat := ((247874580766608855707708919027530817425560811947735 : Rat) / 1735004931552938685842151243797648552364198221645357)
def q11EdgeS005G021082P04LogH4 : Rat := ((52218996217775683210488788 : Rat) / 469937593731287499508758771)
def q11EdgeS005G021082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G021082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G021082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G021082P04LogP1 : Rat := ((412002823378387477041 : Rat) / 4746844381124116156654129)
def q11EdgeS005G021082P04LogP2 : Rat := ((169746326471762746600656456267453302115681 : Rat) / 22532531578609593322625340828540890290444132748641)
def q11EdgeS005G021082P04LogP3 : Rat := ((69935965764475765596332330449521799133761851477299881113579921 : Rat) / 106958420916424659075424036177081049306296131494804889550533965254731788689)
def q11EdgeS005G021082P04LogP4 : Rat := ((28813815350658262180820934359354937604923292397509597700187771785653734870706093761 : Rat) / 507714979341038531667958472183209991137828024208973512794761667578654895912115109090195409687346881)
def q11EdgeS005G021082P04LogP5 : Rat := ((11871373276774725821233177958734270642649839662781292252700462351126036565157450809399890459449180841201 : Rat) / 2410043996897555468664079438744100616592101712552250137834535068741622138265500603592745892244267164606024750851683963921649)
def q11EdgeS005G021082P04LogP6 : Rat := ((4891039307409926356609800165470836006785789219778806960503607266542151661782881214252231223875717449825068567479200454366241 : Rat) / 11440103804935068007326187240554032765146174238604007012440115436192201275041769113303237240975616123730578598583010271162429383882927938697348338721)
theorem q11EdgeS005G021082P04LogH6_exact : hsum (q11EdgeS005G021082P04LogY ^ 2) 6 0 = q11EdgeS005G021082P04LogH6 := by
  have hBridge1 : q11EdgeS005G021082P04LogY = N3.frac (-20297852679) (2178725402873) := by simp only [q11EdgeS005G021082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2178725402873 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2178725402873 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4746844381124116156654129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-20297852679 : Int) * (-20297852679 : Int) * (4746844381124116156654129 : Int) = (412002823378387477041 : Int) * 2178725402873 * 2178725402873 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P04LogY * q11EdgeS005G021082P04LogY) = N3.frac (412002823378387477041) (4746844381124116156654129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P04LogY ^ 2) = (q11EdgeS005G021082P04LogY * q11EdgeS005G021082P04LogY) := pow_two q11EdgeS005G021082P04LogY
  have hBridge8 : (q11EdgeS005G021082P04LogY ^ 2) = N3.frac (412002823378387477041) (4746844381124116156654129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G021082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G021082P04LogH5_exact : hsum (q11EdgeS005G021082P04LogY ^ 2) 5 1 = q11EdgeS005G021082P04LogH5 := by
  have hBridge1 : q11EdgeS005G021082P04LogY = N3.frac (-20297852679) (2178725402873) := by simp only [q11EdgeS005G021082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2178725402873 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2178725402873 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4746844381124116156654129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-20297852679 : Int) * (-20297852679 : Int) * (4746844381124116156654129 : Int) = (412002823378387477041 : Int) * 2178725402873 * 2178725402873 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P04LogY * q11EdgeS005G021082P04LogY) = N3.frac (412002823378387477041) (4746844381124116156654129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P04LogY ^ 2) = (q11EdgeS005G021082P04LogY * q11EdgeS005G021082P04LogY) := pow_two q11EdgeS005G021082P04LogY
  have hBridge8 : (q11EdgeS005G021082P04LogY ^ 2) = N3.frac (412002823378387477041) (4746844381124116156654129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4746844381124116156654129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (412002823378387477041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4746844381124116156654129 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P04LogY ^ 2) * q11EdgeS005G021082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G021082P04LogY ^ 2) * q11EdgeS005G021082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G021082P04LogY ^ 2) * q11EdgeS005G021082P04LogH6)) = q11EdgeS005G021082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P04LogY ^ 2) 5 0 q11EdgeS005G021082P04LogH6 q11EdgeS005G021082P04LogH5 q11EdgeS005G021082P04LogH6_exact hBridge32
theorem q11EdgeS005G021082P04LogH4_exact : hsum (q11EdgeS005G021082P04LogY ^ 2) 4 2 = q11EdgeS005G021082P04LogH4 := by
  have hBridge1 : q11EdgeS005G021082P04LogY = N3.frac (-20297852679) (2178725402873) := by simp only [q11EdgeS005G021082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2178725402873 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2178725402873 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4746844381124116156654129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-20297852679 : Int) * (-20297852679 : Int) * (4746844381124116156654129 : Int) = (412002823378387477041 : Int) * 2178725402873 * 2178725402873 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P04LogY * q11EdgeS005G021082P04LogY) = N3.frac (412002823378387477041) (4746844381124116156654129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P04LogY ^ 2) = (q11EdgeS005G021082P04LogY * q11EdgeS005G021082P04LogY) := pow_two q11EdgeS005G021082P04LogY
  have hBridge8 : (q11EdgeS005G021082P04LogY ^ 2) = N3.frac (412002823378387477041) (4746844381124116156654129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P04LogH4 = N3.frac (52218996217775683210488788) (469937593731287499508758771) := by simp only [q11EdgeS005G021082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4746844381124116156654129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (52215288192365277723195419 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (412002823378387477041 : Int) * (1 : Int) * (52215288192365277723195419 : Int) = (412002823378387477041 : Int) * 4746844381124116156654129 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P04LogY ^ 2) * q11EdgeS005G021082P04LogH5) = N3.frac (412002823378387477041) (52215288192365277723195419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (52215288192365277723195419 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (469937593731287499508758771 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 52215288192365277723195419 + (412002823378387477041 : Int) * 9) * (469937593731287499508758771 : Int) = (52218996217775683210488788 : Int) * 9 * 52215288192365277723195419 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G021082P04LogY ^ 2) * q11EdgeS005G021082P04LogH5)) = N3.frac (52218996217775683210488788) (469937593731287499508758771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (469937593731287499508758771 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (469937593731287499508758771 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (52218996217775683210488788 : Int) * 469937593731287499508758771 = (52218996217775683210488788 : Int) * 469937593731287499508758771 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G021082P04LogY ^ 2) * q11EdgeS005G021082P04LogH5)) = q11EdgeS005G021082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P04LogY ^ 2) 4 1 q11EdgeS005G021082P04LogH5 q11EdgeS005G021082P04LogH4 q11EdgeS005G021082P04LogH5_exact hBridge32
theorem q11EdgeS005G021082P04LogH3_exact : hsum (q11EdgeS005G021082P04LogY ^ 2) 3 3 = q11EdgeS005G021082P04LogH3 := by
  have hBridge1 : q11EdgeS005G021082P04LogY = N3.frac (-20297852679) (2178725402873) := by simp only [q11EdgeS005G021082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2178725402873 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2178725402873 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4746844381124116156654129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-20297852679 : Int) * (-20297852679 : Int) * (4746844381124116156654129 : Int) = (412002823378387477041 : Int) * 2178725402873 * 2178725402873 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P04LogY * q11EdgeS005G021082P04LogY) = N3.frac (412002823378387477041) (4746844381124116156654129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P04LogY ^ 2) = (q11EdgeS005G021082P04LogY * q11EdgeS005G021082P04LogY) := pow_two q11EdgeS005G021082P04LogY
  have hBridge8 : (q11EdgeS005G021082P04LogY ^ 2) = N3.frac (412002823378387477041) (4746844381124116156654129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P04LogH3 = N3.frac (247874580766608855707708919027530817425560811947735) (1735004931552938685842151243797648552364198221645357) := by simp only [q11EdgeS005G021082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P04LogH4 = N3.frac (52218996217775683210488788) (469937593731287499508758771) := by simp only [q11EdgeS005G021082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4746844381124116156654129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (469937593731287499508758771 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (247857847364705526548878749113949793194885460235051 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (412002823378387477041 : Int) * (52218996217775683210488788 : Int) * (247857847364705526548878749113949793194885460235051 : Int) = (2390485986189879832881416225860604382193101812 : Int) * 4746844381124116156654129 * 469937593731287499508758771 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P04LogY ^ 2) * q11EdgeS005G021082P04LogH4) = N3.frac (2390485986189879832881416225860604382193101812) (247857847364705526548878749113949793194885460235051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (247857847364705526548878749113949793194885460235051 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1735004931552938685842151243797648552364198221645357 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 247857847364705526548878749113949793194885460235051 + (2390485986189879832881416225860604382193101812 : Int) * 7) * (1735004931552938685842151243797648552364198221645357 : Int) = (247874580766608855707708919027530817425560811947735 : Int) * 7 * 247857847364705526548878749113949793194885460235051 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G021082P04LogY ^ 2) * q11EdgeS005G021082P04LogH4)) = N3.frac (247874580766608855707708919027530817425560811947735) (1735004931552938685842151243797648552364198221645357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1735004931552938685842151243797648552364198221645357 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1735004931552938685842151243797648552364198221645357 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (247874580766608855707708919027530817425560811947735 : Int) * 1735004931552938685842151243797648552364198221645357 = (247874580766608855707708919027530817425560811947735 : Int) * 1735004931552938685842151243797648552364198221645357 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G021082P04LogY ^ 2) * q11EdgeS005G021082P04LogH4)) = q11EdgeS005G021082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P04LogY ^ 2) 3 2 q11EdgeS005G021082P04LogH4 q11EdgeS005G021082P04LogH3 q11EdgeS005G021082P04LogH4_exact hBridge32
theorem q11EdgeS005G021082P04LogH2_exact : hsum (q11EdgeS005G021082P04LogY ^ 2) 2 4 = q11EdgeS005G021082P04LogH2 := by
  have hBridge1 : q11EdgeS005G021082P04LogY = N3.frac (-20297852679) (2178725402873) := by simp only [q11EdgeS005G021082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2178725402873 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2178725402873 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4746844381124116156654129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-20297852679 : Int) * (-20297852679 : Int) * (4746844381124116156654129 : Int) = (412002823378387477041 : Int) * 2178725402873 * 2178725402873 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P04LogY * q11EdgeS005G021082P04LogY) = N3.frac (412002823378387477041) (4746844381124116156654129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P04LogY ^ 2) = (q11EdgeS005G021082P04LogY * q11EdgeS005G021082P04LogY) := pow_two q11EdgeS005G021082P04LogY
  have hBridge8 : (q11EdgeS005G021082P04LogY ^ 2) = N3.frac (412002823378387477041) (4746844381124116156654129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P04LogH2 = N3.frac (8236309035700296633757287027865591542094322472060507361905681964093369989728) (41178992052823493744038253928176203982924010625499882476955576623071738645265) := by simp only [q11EdgeS005G021082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P04LogH3 = N3.frac (247874580766608855707708919027530817425560811947735) (1735004931552938685842151243797648552364198221645357) := by simp only [q11EdgeS005G021082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4746844381124116156654129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1735004931552938685842151243797648552364198221645357 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8235798410564698748807650785635240796584802125099976495391115324614347729053 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (412002823378387477041 : Int) * (247874580766608855707708919027530817425560811947735 : Int) * (8235798410564698748807650785635240796584802125099976495391115324614347729053 : Int) = (102125027119576989927248446070149101904069392106173302913327895804452135 : Int) * 4746844381124116156654129 * 1735004931552938685842151243797648552364198221645357 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P04LogY ^ 2) * q11EdgeS005G021082P04LogH3) = N3.frac (102125027119576989927248446070149101904069392106173302913327895804452135) (8235798410564698748807650785635240796584802125099976495391115324614347729053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8235798410564698748807650785635240796584802125099976495391115324614347729053 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (41178992052823493744038253928176203982924010625499882476955576623071738645265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8235798410564698748807650785635240796584802125099976495391115324614347729053 + (102125027119576989927248446070149101904069392106173302913327895804452135 : Int) * 5) * (41178992052823493744038253928176203982924010625499882476955576623071738645265 : Int) = (8236309035700296633757287027865591542094322472060507361905681964093369989728 : Int) * 5 * 8235798410564698748807650785635240796584802125099976495391115324614347729053 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G021082P04LogY ^ 2) * q11EdgeS005G021082P04LogH3)) = N3.frac (8236309035700296633757287027865591542094322472060507361905681964093369989728) (41178992052823493744038253928176203982924010625499882476955576623071738645265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41178992052823493744038253928176203982924010625499882476955576623071738645265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (41178992052823493744038253928176203982924010625499882476955576623071738645265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8236309035700296633757287027865591542094322472060507361905681964093369989728 : Int) * 41178992052823493744038253928176203982924010625499882476955576623071738645265 = (8236309035700296633757287027865591542094322472060507361905681964093369989728 : Int) * 41178992052823493744038253928176203982924010625499882476955576623071738645265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G021082P04LogY ^ 2) * q11EdgeS005G021082P04LogH3)) = q11EdgeS005G021082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P04LogY ^ 2) 2 3 q11EdgeS005G021082P04LogH3 q11EdgeS005G021082P04LogH2 q11EdgeS005G021082P04LogH3_exact hBridge32
theorem q11EdgeS005G021082P04LogH1_exact : hsum (q11EdgeS005G021082P04LogY ^ 2) 1 5 = q11EdgeS005G021082P04LogH1 := by
  have hBridge1 : q11EdgeS005G021082P04LogY = N3.frac (-20297852679) (2178725402873) := by simp only [q11EdgeS005G021082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2178725402873 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2178725402873 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4746844381124116156654129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-20297852679 : Int) * (-20297852679 : Int) * (4746844381124116156654129 : Int) = (412002823378387477041 : Int) * 2178725402873 * 2178725402873 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P04LogY * q11EdgeS005G021082P04LogY) = N3.frac (412002823378387477041) (4746844381124116156654129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P04LogY ^ 2) = (q11EdgeS005G021082P04LogY * q11EdgeS005G021082P04LogY) := pow_two q11EdgeS005G021082P04LogY
  have hBridge8 : (q11EdgeS005G021082P04LogY ^ 2) = N3.frac (412002823378387477041) (4746844381124116156654129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P04LogH1 = N3.frac (195480447194030611030737593869118340473295981488967690526651354025449072578514958734201770295646053729) (586410801138899504076492035371607539764191367961364407277949726053346404778492950999175698188885647555) := by simp only [q11EdgeS005G021082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P04LogH2 = N3.frac (8236309035700296633757287027865591542094322472060507361905681964093369989728) (41178992052823493744038253928176203982924010625499882476955576623071738645265) := by simp only [q11EdgeS005G021082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4746844381124116156654129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (41178992052823493744038253928176203982924010625499882476955576623071738645265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (195470267046299834692164011790535846588063789320454802425983242017782134926164316999725232729628549185 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (412002823378387477041 : Int) * (8236309035700296633757287027865591542094322472060507361905681964093369989728 : Int) * (195470267046299834692164011790535846588063789320454802425983242017782134926164316999725232729628549185 : Int) = (3393382576925446191194026194164628410730722837629366889370669222312550783547244825512522005834848 : Int) * 4746844381124116156654129 * 41178992052823493744038253928176203982924010625499882476955576623071738645265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P04LogY ^ 2) * q11EdgeS005G021082P04LogH2) = N3.frac (3393382576925446191194026194164628410730722837629366889370669222312550783547244825512522005834848) (195470267046299834692164011790535846588063789320454802425983242017782134926164316999725232729628549185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (195470267046299834692164011790535846588063789320454802425983242017782134926164316999725232729628549185 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (586410801138899504076492035371607539764191367961364407277949726053346404778492950999175698188885647555 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 195470267046299834692164011790535846588063789320454802425983242017782134926164316999725232729628549185 + (3393382576925446191194026194164628410730722837629366889370669222312550783547244825512522005834848 : Int) * 3) * (586410801138899504076492035371607539764191367961364407277949726053346404778492950999175698188885647555 : Int) = (195480447194030611030737593869118340473295981488967690526651354025449072578514958734201770295646053729 : Int) * 3 * 195470267046299834692164011790535846588063789320454802425983242017782134926164316999725232729628549185 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G021082P04LogY ^ 2) * q11EdgeS005G021082P04LogH2)) = N3.frac (195480447194030611030737593869118340473295981488967690526651354025449072578514958734201770295646053729) (586410801138899504076492035371607539764191367961364407277949726053346404778492950999175698188885647555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (586410801138899504076492035371607539764191367961364407277949726053346404778492950999175698188885647555 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (586410801138899504076492035371607539764191367961364407277949726053346404778492950999175698188885647555 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (195480447194030611030737593869118340473295981488967690526651354025449072578514958734201770295646053729 : Int) * 586410801138899504076492035371607539764191367961364407277949726053346404778492950999175698188885647555 = (195480447194030611030737593869118340473295981488967690526651354025449072578514958734201770295646053729 : Int) * 586410801138899504076492035371607539764191367961364407277949726053346404778492950999175698188885647555 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G021082P04LogY ^ 2) * q11EdgeS005G021082P04LogH2)) = q11EdgeS005G021082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P04LogY ^ 2) 1 4 q11EdgeS005G021082P04LogH2 q11EdgeS005G021082P04LogH1 q11EdgeS005G021082P04LogH2_exact hBridge32
theorem q11EdgeS005G021082P04LogH0_exact : hsum (q11EdgeS005G021082P04LogY ^ 2) 0 6 = q11EdgeS005G021082P04LogH0 := by
  have hBridge1 : q11EdgeS005G021082P04LogY = N3.frac (-20297852679) (2178725402873) := by simp only [q11EdgeS005G021082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2178725402873 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2178725402873 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4746844381124116156654129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-20297852679 : Int) * (-20297852679 : Int) * (4746844381124116156654129 : Int) = (412002823378387477041 : Int) * 2178725402873 * 2178725402873 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P04LogY * q11EdgeS005G021082P04LogY) = N3.frac (412002823378387477041) (4746844381124116156654129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P04LogY ^ 2) = (q11EdgeS005G021082P04LogY * q11EdgeS005G021082P04LogY) := pow_two q11EdgeS005G021082P04LogY
  have hBridge8 : (q11EdgeS005G021082P04LogY ^ 2) = N3.frac (412002823378387477041) (4746844381124116156654129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P04LogH0 = N3.frac (927893784970945258900243142082862053611772999232250556978336676478054257070272731125215914249919963891160983412533207523146828) (927866938805558855435670583916478737387959159332616303066296001465524523232217732383207168514042858373319529077898326109834865) := by simp only [q11EdgeS005G021082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P04LogH1 = N3.frac (195480447194030611030737593869118340473295981488967690526651354025449072578514958734201770295646053729) (586410801138899504076492035371607539764191367961364407277949726053346404778492950999175698188885647555) := by simp only [q11EdgeS005G021082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4746844381124116156654129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (586410801138899504076492035371607539764191367961364407277949726053346404778492950999175698188885647555 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (927866938805558855435670583916478737387959159332616303066296001465524523232217732383207168514042858373319529077898326109834865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (412002823378387477041 : Int) * (195480447194030611030737593869118340473295981488967690526651354025449072578514958734201770295646053729 : Int) * (927866938805558855435670583916478737387959159332616303066296001465524523232217732383207168514042858373319529077898326109834865 : Int) = (26846165386403464572558166383316223813839899634253912040675012529733838054998742008745735877105517841454334634881413311963 : Int) * 4746844381124116156654129 * 586410801138899504076492035371607539764191367961364407277949726053346404778492950999175698188885647555 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P04LogY ^ 2) * q11EdgeS005G021082P04LogH1) = N3.frac (26846165386403464572558166383316223813839899634253912040675012529733838054998742008745735877105517841454334634881413311963) (927866938805558855435670583916478737387959159332616303066296001465524523232217732383207168514042858373319529077898326109834865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (927866938805558855435670583916478737387959159332616303066296001465524523232217732383207168514042858373319529077898326109834865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (927866938805558855435670583916478737387959159332616303066296001465524523232217732383207168514042858373319529077898326109834865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 927866938805558855435670583916478737387959159332616303066296001465524523232217732383207168514042858373319529077898326109834865 + (26846165386403464572558166383316223813839899634253912040675012529733838054998742008745735877105517841454334634881413311963 : Int) * 1) * (927866938805558855435670583916478737387959159332616303066296001465524523232217732383207168514042858373319529077898326109834865 : Int) = (927893784970945258900243142082862053611772999232250556978336676478054257070272731125215914249919963891160983412533207523146828 : Int) * 1 * 927866938805558855435670583916478737387959159332616303066296001465524523232217732383207168514042858373319529077898326109834865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G021082P04LogY ^ 2) * q11EdgeS005G021082P04LogH1)) = N3.frac (927893784970945258900243142082862053611772999232250556978336676478054257070272731125215914249919963891160983412533207523146828) (927866938805558855435670583916478737387959159332616303066296001465524523232217732383207168514042858373319529077898326109834865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (927866938805558855435670583916478737387959159332616303066296001465524523232217732383207168514042858373319529077898326109834865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (927866938805558855435670583916478737387959159332616303066296001465524523232217732383207168514042858373319529077898326109834865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (927893784970945258900243142082862053611772999232250556978336676478054257070272731125215914249919963891160983412533207523146828 : Int) * 927866938805558855435670583916478737387959159332616303066296001465524523232217732383207168514042858373319529077898326109834865 = (927893784970945258900243142082862053611772999232250556978336676478054257070272731125215914249919963891160983412533207523146828 : Int) * 927866938805558855435670583916478737387959159332616303066296001465524523232217732383207168514042858373319529077898326109834865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G021082P04LogY ^ 2) * q11EdgeS005G021082P04LogH1)) = q11EdgeS005G021082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P04LogY ^ 2) 0 5 q11EdgeS005G021082P04LogH1 q11EdgeS005G021082P04LogH0 q11EdgeS005G021082P04LogH1_exact hBridge32
theorem q11EdgeS005G021082P04LogP0_exact : (q11EdgeS005G021082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G021082P04LogP0 := by
  have hBridge1 : q11EdgeS005G021082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G021082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G021082P04LogP1_exact : (q11EdgeS005G021082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G021082P04LogP1 := by
  have hBridge1 : q11EdgeS005G021082P04LogP1 = N3.frac (412002823378387477041) (4746844381124116156654129) := by simp only [q11EdgeS005G021082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P04LogY = N3.frac (-20297852679) (2178725402873) := by simp only [q11EdgeS005G021082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2178725402873 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2178725402873 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4746844381124116156654129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-20297852679 : Int) * (-20297852679 : Int) * (4746844381124116156654129 : Int) = (412002823378387477041 : Int) * 2178725402873 * 2178725402873 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P04LogY * q11EdgeS005G021082P04LogY) = N3.frac (412002823378387477041) (4746844381124116156654129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P04LogY ^ 2) = (q11EdgeS005G021082P04LogY * q11EdgeS005G021082P04LogY) := pow_two q11EdgeS005G021082P04LogY
  have hBridge10 : (q11EdgeS005G021082P04LogY ^ 2) = N3.frac (412002823378387477041) (4746844381124116156654129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4746844381124116156654129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4746844381124116156654129 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (412002823378387477041 : Int) * (4746844381124116156654129 : Int) = (412002823378387477041 : Int) * 1 * 4746844381124116156654129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P04LogP0 * (q11EdgeS005G021082P04LogY ^ 2)) = N3.frac (412002823378387477041) (4746844381124116156654129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4746844381124116156654129 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4746844381124116156654129 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (412002823378387477041 : Int) * 4746844381124116156654129 = (412002823378387477041 : Int) * 4746844381124116156654129 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P04LogP0 * (q11EdgeS005G021082P04LogY ^ 2)) = q11EdgeS005G021082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P04LogY ^ 2) 0 q11EdgeS005G021082P04LogP0 q11EdgeS005G021082P04LogP1 q11EdgeS005G021082P04LogP0_exact hBridge19
theorem q11EdgeS005G021082P04LogP2_exact : (q11EdgeS005G021082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G021082P04LogP2 := by
  have hBridge1 : q11EdgeS005G021082P04LogP2 = N3.frac (169746326471762746600656456267453302115681) (22532531578609593322625340828540890290444132748641) := by simp only [q11EdgeS005G021082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P04LogP1 = N3.frac (412002823378387477041) (4746844381124116156654129) := by simp only [q11EdgeS005G021082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P04LogY = N3.frac (-20297852679) (2178725402873) := by simp only [q11EdgeS005G021082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2178725402873 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2178725402873 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4746844381124116156654129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-20297852679 : Int) * (-20297852679 : Int) * (4746844381124116156654129 : Int) = (412002823378387477041 : Int) * 2178725402873 * 2178725402873 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P04LogY * q11EdgeS005G021082P04LogY) = N3.frac (412002823378387477041) (4746844381124116156654129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P04LogY ^ 2) = (q11EdgeS005G021082P04LogY * q11EdgeS005G021082P04LogY) := pow_two q11EdgeS005G021082P04LogY
  have hBridge10 : (q11EdgeS005G021082P04LogY ^ 2) = N3.frac (412002823378387477041) (4746844381124116156654129) := hBridge9.trans hBridge8
  have hInt11 : (4746844381124116156654129 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4746844381124116156654129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (22532531578609593322625340828540890290444132748641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (412002823378387477041 : Int) * (412002823378387477041 : Int) * (22532531578609593322625340828540890290444132748641 : Int) = (169746326471762746600656456267453302115681 : Int) * 4746844381124116156654129 * 4746844381124116156654129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P04LogP1 * (q11EdgeS005G021082P04LogY ^ 2)) = N3.frac (169746326471762746600656456267453302115681) (22532531578609593322625340828540890290444132748641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22532531578609593322625340828540890290444132748641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (22532531578609593322625340828540890290444132748641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (169746326471762746600656456267453302115681 : Int) * 22532531578609593322625340828540890290444132748641 = (169746326471762746600656456267453302115681 : Int) * 22532531578609593322625340828540890290444132748641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P04LogP1 * (q11EdgeS005G021082P04LogY ^ 2)) = q11EdgeS005G021082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P04LogY ^ 2) 1 q11EdgeS005G021082P04LogP1 q11EdgeS005G021082P04LogP2 q11EdgeS005G021082P04LogP1_exact hBridge19
theorem q11EdgeS005G021082P04LogP3_exact : (q11EdgeS005G021082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G021082P04LogP3 := by
  have hBridge1 : q11EdgeS005G021082P04LogP3 = N3.frac (69935965764475765596332330449521799133761851477299881113579921) (106958420916424659075424036177081049306296131494804889550533965254731788689) := by simp only [q11EdgeS005G021082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P04LogP2 = N3.frac (169746326471762746600656456267453302115681) (22532531578609593322625340828540890290444132748641) := by simp only [q11EdgeS005G021082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P04LogY = N3.frac (-20297852679) (2178725402873) := by simp only [q11EdgeS005G021082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2178725402873 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2178725402873 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4746844381124116156654129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-20297852679 : Int) * (-20297852679 : Int) * (4746844381124116156654129 : Int) = (412002823378387477041 : Int) * 2178725402873 * 2178725402873 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P04LogY * q11EdgeS005G021082P04LogY) = N3.frac (412002823378387477041) (4746844381124116156654129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P04LogY ^ 2) = (q11EdgeS005G021082P04LogY * q11EdgeS005G021082P04LogY) := pow_two q11EdgeS005G021082P04LogY
  have hBridge10 : (q11EdgeS005G021082P04LogY ^ 2) = N3.frac (412002823378387477041) (4746844381124116156654129) := hBridge9.trans hBridge8
  have hInt11 : (22532531578609593322625340828540890290444132748641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4746844381124116156654129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (106958420916424659075424036177081049306296131494804889550533965254731788689 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (169746326471762746600656456267453302115681 : Int) * (412002823378387477041 : Int) * (106958420916424659075424036177081049306296131494804889550533965254731788689 : Int) = (69935965764475765596332330449521799133761851477299881113579921 : Int) * 22532531578609593322625340828540890290444132748641 * 4746844381124116156654129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P04LogP2 * (q11EdgeS005G021082P04LogY ^ 2)) = N3.frac (69935965764475765596332330449521799133761851477299881113579921) (106958420916424659075424036177081049306296131494804889550533965254731788689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (106958420916424659075424036177081049306296131494804889550533965254731788689 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (106958420916424659075424036177081049306296131494804889550533965254731788689 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (69935965764475765596332330449521799133761851477299881113579921 : Int) * 106958420916424659075424036177081049306296131494804889550533965254731788689 = (69935965764475765596332330449521799133761851477299881113579921 : Int) * 106958420916424659075424036177081049306296131494804889550533965254731788689 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P04LogP2 * (q11EdgeS005G021082P04LogY ^ 2)) = q11EdgeS005G021082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P04LogY ^ 2) 2 q11EdgeS005G021082P04LogP2 q11EdgeS005G021082P04LogP3 q11EdgeS005G021082P04LogP2_exact hBridge19
theorem q11EdgeS005G021082P04LogP4_exact : (q11EdgeS005G021082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G021082P04LogP4 := by
  have hBridge1 : q11EdgeS005G021082P04LogP4 = N3.frac (28813815350658262180820934359354937604923292397509597700187771785653734870706093761) (507714979341038531667958472183209991137828024208973512794761667578654895912115109090195409687346881) := by simp only [q11EdgeS005G021082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P04LogP3 = N3.frac (69935965764475765596332330449521799133761851477299881113579921) (106958420916424659075424036177081049306296131494804889550533965254731788689) := by simp only [q11EdgeS005G021082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P04LogY = N3.frac (-20297852679) (2178725402873) := by simp only [q11EdgeS005G021082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2178725402873 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2178725402873 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4746844381124116156654129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-20297852679 : Int) * (-20297852679 : Int) * (4746844381124116156654129 : Int) = (412002823378387477041 : Int) * 2178725402873 * 2178725402873 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P04LogY * q11EdgeS005G021082P04LogY) = N3.frac (412002823378387477041) (4746844381124116156654129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P04LogY ^ 2) = (q11EdgeS005G021082P04LogY * q11EdgeS005G021082P04LogY) := pow_two q11EdgeS005G021082P04LogY
  have hBridge10 : (q11EdgeS005G021082P04LogY ^ 2) = N3.frac (412002823378387477041) (4746844381124116156654129) := hBridge9.trans hBridge8
  have hInt11 : (106958420916424659075424036177081049306296131494804889550533965254731788689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4746844381124116156654129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (507714979341038531667958472183209991137828024208973512794761667578654895912115109090195409687346881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (69935965764475765596332330449521799133761851477299881113579921 : Int) * (412002823378387477041 : Int) * (507714979341038531667958472183209991137828024208973512794761667578654895912115109090195409687346881 : Int) = (28813815350658262180820934359354937604923292397509597700187771785653734870706093761 : Int) * 106958420916424659075424036177081049306296131494804889550533965254731788689 * 4746844381124116156654129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P04LogP3 * (q11EdgeS005G021082P04LogY ^ 2)) = N3.frac (28813815350658262180820934359354937604923292397509597700187771785653734870706093761) (507714979341038531667958472183209991137828024208973512794761667578654895912115109090195409687346881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (507714979341038531667958472183209991137828024208973512794761667578654895912115109090195409687346881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (507714979341038531667958472183209991137828024208973512794761667578654895912115109090195409687346881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (28813815350658262180820934359354937604923292397509597700187771785653734870706093761 : Int) * 507714979341038531667958472183209991137828024208973512794761667578654895912115109090195409687346881 = (28813815350658262180820934359354937604923292397509597700187771785653734870706093761 : Int) * 507714979341038531667958472183209991137828024208973512794761667578654895912115109090195409687346881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P04LogP3 * (q11EdgeS005G021082P04LogY ^ 2)) = q11EdgeS005G021082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P04LogY ^ 2) 3 q11EdgeS005G021082P04LogP3 q11EdgeS005G021082P04LogP4 q11EdgeS005G021082P04LogP3_exact hBridge19
theorem q11EdgeS005G021082P04LogP5_exact : (q11EdgeS005G021082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G021082P04LogP5 := by
  have hBridge1 : q11EdgeS005G021082P04LogP5 = N3.frac (11871373276774725821233177958734270642649839662781292252700462351126036565157450809399890459449180841201) (2410043996897555468664079438744100616592101712552250137834535068741622138265500603592745892244267164606024750851683963921649) := by simp only [q11EdgeS005G021082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P04LogP4 = N3.frac (28813815350658262180820934359354937604923292397509597700187771785653734870706093761) (507714979341038531667958472183209991137828024208973512794761667578654895912115109090195409687346881) := by simp only [q11EdgeS005G021082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P04LogY = N3.frac (-20297852679) (2178725402873) := by simp only [q11EdgeS005G021082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2178725402873 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2178725402873 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4746844381124116156654129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-20297852679 : Int) * (-20297852679 : Int) * (4746844381124116156654129 : Int) = (412002823378387477041 : Int) * 2178725402873 * 2178725402873 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P04LogY * q11EdgeS005G021082P04LogY) = N3.frac (412002823378387477041) (4746844381124116156654129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P04LogY ^ 2) = (q11EdgeS005G021082P04LogY * q11EdgeS005G021082P04LogY) := pow_two q11EdgeS005G021082P04LogY
  have hBridge10 : (q11EdgeS005G021082P04LogY ^ 2) = N3.frac (412002823378387477041) (4746844381124116156654129) := hBridge9.trans hBridge8
  have hInt11 : (507714979341038531667958472183209991137828024208973512794761667578654895912115109090195409687346881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4746844381124116156654129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2410043996897555468664079438744100616592101712552250137834535068741622138265500603592745892244267164606024750851683963921649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (28813815350658262180820934359354937604923292397509597700187771785653734870706093761 : Int) * (412002823378387477041 : Int) * (2410043996897555468664079438744100616592101712552250137834535068741622138265500603592745892244267164606024750851683963921649 : Int) = (11871373276774725821233177958734270642649839662781292252700462351126036565157450809399890459449180841201 : Int) * 507714979341038531667958472183209991137828024208973512794761667578654895912115109090195409687346881 * 4746844381124116156654129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P04LogP4 * (q11EdgeS005G021082P04LogY ^ 2)) = N3.frac (11871373276774725821233177958734270642649839662781292252700462351126036565157450809399890459449180841201) (2410043996897555468664079438744100616592101712552250137834535068741622138265500603592745892244267164606024750851683963921649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2410043996897555468664079438744100616592101712552250137834535068741622138265500603592745892244267164606024750851683963921649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2410043996897555468664079438744100616592101712552250137834535068741622138265500603592745892244267164606024750851683963921649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11871373276774725821233177958734270642649839662781292252700462351126036565157450809399890459449180841201 : Int) * 2410043996897555468664079438744100616592101712552250137834535068741622138265500603592745892244267164606024750851683963921649 = (11871373276774725821233177958734270642649839662781292252700462351126036565157450809399890459449180841201 : Int) * 2410043996897555468664079438744100616592101712552250137834535068741622138265500603592745892244267164606024750851683963921649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P04LogP4 * (q11EdgeS005G021082P04LogY ^ 2)) = q11EdgeS005G021082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P04LogY ^ 2) 4 q11EdgeS005G021082P04LogP4 q11EdgeS005G021082P04LogP5 q11EdgeS005G021082P04LogP4_exact hBridge19
theorem q11EdgeS005G021082P04LogP6_exact : (q11EdgeS005G021082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G021082P04LogP6 := by
  have hBridge1 : q11EdgeS005G021082P04LogP6 = N3.frac (4891039307409926356609800165470836006785789219778806960503607266542151661782881214252231223875717449825068567479200454366241) (11440103804935068007326187240554032765146174238604007012440115436192201275041769113303237240975616123730578598583010271162429383882927938697348338721) := by simp only [q11EdgeS005G021082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P04LogP5 = N3.frac (11871373276774725821233177958734270642649839662781292252700462351126036565157450809399890459449180841201) (2410043996897555468664079438744100616592101712552250137834535068741622138265500603592745892244267164606024750851683963921649) := by simp only [q11EdgeS005G021082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P04LogY = N3.frac (-20297852679) (2178725402873) := by simp only [q11EdgeS005G021082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2178725402873 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2178725402873 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4746844381124116156654129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-20297852679 : Int) * (-20297852679 : Int) * (4746844381124116156654129 : Int) = (412002823378387477041 : Int) * 2178725402873 * 2178725402873 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P04LogY * q11EdgeS005G021082P04LogY) = N3.frac (412002823378387477041) (4746844381124116156654129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P04LogY ^ 2) = (q11EdgeS005G021082P04LogY * q11EdgeS005G021082P04LogY) := pow_two q11EdgeS005G021082P04LogY
  have hBridge10 : (q11EdgeS005G021082P04LogY ^ 2) = N3.frac (412002823378387477041) (4746844381124116156654129) := hBridge9.trans hBridge8
  have hInt11 : (2410043996897555468664079438744100616592101712552250137834535068741622138265500603592745892244267164606024750851683963921649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4746844381124116156654129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11440103804935068007326187240554032765146174238604007012440115436192201275041769113303237240975616123730578598583010271162429383882927938697348338721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11871373276774725821233177958734270642649839662781292252700462351126036565157450809399890459449180841201 : Int) * (412002823378387477041 : Int) * (11440103804935068007326187240554032765146174238604007012440115436192201275041769113303237240975616123730578598583010271162429383882927938697348338721 : Int) = (4891039307409926356609800165470836006785789219778806960503607266542151661782881214252231223875717449825068567479200454366241 : Int) * 2410043996897555468664079438744100616592101712552250137834535068741622138265500603592745892244267164606024750851683963921649 * 4746844381124116156654129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P04LogP5 * (q11EdgeS005G021082P04LogY ^ 2)) = N3.frac (4891039307409926356609800165470836006785789219778806960503607266542151661782881214252231223875717449825068567479200454366241) (11440103804935068007326187240554032765146174238604007012440115436192201275041769113303237240975616123730578598583010271162429383882927938697348338721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11440103804935068007326187240554032765146174238604007012440115436192201275041769113303237240975616123730578598583010271162429383882927938697348338721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11440103804935068007326187240554032765146174238604007012440115436192201275041769113303237240975616123730578598583010271162429383882927938697348338721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4891039307409926356609800165470836006785789219778806960503607266542151661782881214252231223875717449825068567479200454366241 : Int) * 11440103804935068007326187240554032765146174238604007012440115436192201275041769113303237240975616123730578598583010271162429383882927938697348338721 = (4891039307409926356609800165470836006785789219778806960503607266542151661782881214252231223875717449825068567479200454366241 : Int) * 11440103804935068007326187240554032765146174238604007012440115436192201275041769113303237240975616123730578598583010271162429383882927938697348338721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P04LogP5 * (q11EdgeS005G021082P04LogY ^ 2)) = q11EdgeS005G021082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P04LogY ^ 2) 5 q11EdgeS005G021082P04LogP5 q11EdgeS005G021082P04LogP6 q11EdgeS005G021082P04LogP5_exact hBridge19
def q11EdgeS005G021082P04LogPositive : QI := ⟨((-10243774059 : Rat) / 549755813888), ((-5121887029 : Rat) / 274877906944)⟩
theorem q11EdgeS005G021082P04LogPositive_exact : logPos q11EdgeS005G021082P04LogArgument q11EdgeS005G021082P04LogK = q11EdgeS005G021082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G021082P04LogArgument q11EdgeS005G021082P04LogK q11EdgeS005G021082P04LogDown q11EdgeS005G021082P04LogUp q11EdgeS005G021082P04LogY q11EdgeS005G021082P04LogH0 q11EdgeS005G021082P04LogP6 q11EdgeS005G021082P04LogPositive
    q11EdgeS005G021082P04LogDown_exact q11EdgeS005G021082P04LogUp_exact q11EdgeS005G021082P04LogY_exact q11EdgeS005G021082P04LogH0_exact q11EdgeS005G021082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P04LogDown = N3.frac (1079213775097) (1099511627776) := by simp only [q11EdgeS005G021082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G021082P04LogUp = N3.frac (539606887549) (549755813888) := by simp only [q11EdgeS005G021082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G021082P04LogY = N3.frac (-20297852679) (2178725402873) := by simp only [q11EdgeS005G021082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G021082P04LogH0 = N3.frac (927893784970945258900243142082862053611772999232250556978336676478054257070272731125215914249919963891160983412533207523146828) (927866938805558855435670583916478737387959159332616303066296001465524523232217732383207168514042858373319529077898326109834865) := by simp only [q11EdgeS005G021082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G021082P04LogP6 = N3.frac (4891039307409926356609800165470836006785789219778806960503607266542151661782881214252231223875717449825068567479200454366241) (11440103804935068007326187240554032765146174238604007012440115436192201275041769113303237240975616123730578598583010271162429383882927938697348338721) := by simp only [q11EdgeS005G021082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1079213775097 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G021082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2178725402873 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-20297852679 : Int) * 1 < (0 : Int) * 2178725402873 := by decide +kernel
  have hBridge16 : q11EdgeS005G021082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G021082P04LogY) = N3.frac (20297852679) (2178725402873) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-20297852679) (2178725402873))
  have hInt18 : (2178725402873 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (927866938805558855435670583916478737387959159332616303066296001465524523232217732383207168514042858373319529077898326109834865 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2021567270061678454720994158878345291299119687116224852707243621020843915299374827119857536640579627367399072424602668753782301094626567145 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-20297852679 : Int) * (927893784970945258900243142082862053611772999232250556978336676478054257070272731125215914249919963891160983412533207523146828 : Int) * (2021567270061678454720994158878345291299119687116224852707243621020843915299374827119857536640579627367399072424602668753782301094626567145 : Int) = (-18834251349099951160530648855277999174891168198406201911161973253614029886581190046730610529511172214603785231580361728500168797230152212 : Int) * 2178725402873 * 927866938805558855435670583916478737387959159332616303066296001465524523232217732383207168514042858373319529077898326109834865 := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082P04LogY * q11EdgeS005G021082P04LogH0) = N3.frac (-18834251349099951160530648855277999174891168198406201911161973253614029886581190046730610529511172214603785231580361728500168797230152212) (2021567270061678454720994158878345291299119687116224852707243621020843915299374827119857536640579627367399072424602668753782301094626567145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2021567270061678454720994158878345291299119687116224852707243621020843915299374827119857536640579627367399072424602668753782301094626567145 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2021567270061678454720994158878345291299119687116224852707243621020843915299374827119857536640579627367399072424602668753782301094626567145 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-18834251349099951160530648855277999174891168198406201911161973253614029886581190046730610529511172214603785231580361728500168797230152212 : Int) * (2021567270061678454720994158878345291299119687116224852707243621020843915299374827119857536640579627367399072424602668753782301094626567145 : Int) = (-37668502698199902321061297710555998349782336396812403822323946507228059773162380093461221059022344429207570463160723457000337594460304424 : Int) * 1 * 2021567270061678454720994158878345291299119687116224852707243621020843915299374827119857536640579627367399072424602668753782301094626567145 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G021082P04LogY * q11EdgeS005G021082P04LogH0)) = N3.frac (-37668502698199902321061297710555998349782336396812403822323946507228059773162380093461221059022344429207570463160723457000337594460304424) (2021567270061678454720994158878345291299119687116224852707243621020843915299374827119857536640579627367399072424602668753782301094626567145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2178725402873 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (11440103804935068007326187240554032765146174238604007012440115436192201275041769113303237240975616123730578598583010271162429383882927938697348338721 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (24924844771316096249867400611199117199967940660737169207290707626504479848026082691284243541659696222744299472907160799971460933421745346305207706096727990545433 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (20297852679 : Int) * (4891039307409926356609800165470836006785789219778806960503607266542151661782881214252231223875717449825068567479200454366241 : Int) * (24924844771316096249867400611199117199967940660737169207290707626504479848026082691284243541659696222744299472907160799971460933421745346305207706096727990545433 : Int) = (99277595309004878248704941646356851936706593893816576650681991944346480174543957371048424529273180201978816103766381219435822129009639 : Int) * 2178725402873 * 11440103804935068007326187240554032765146174238604007012440115436192201275041769113303237240975616123730578598583010271162429383882927938697348338721 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G021082P04LogY) * q11EdgeS005G021082P04LogP6) = N3.frac (99277595309004878248704941646356851936706593893816576650681991944346480174543957371048424529273180201978816103766381219435822129009639) (24924844771316096249867400611199117199967940660737169207290707626504479848026082691284243541659696222744299472907160799971460933421745346305207706096727990545433) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2178725402873 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2178725402873 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4746844381124116156654129 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-20297852679 : Int) * (-20297852679 : Int) * (4746844381124116156654129 : Int) = (412002823378387477041 : Int) * 2178725402873 * 2178725402873 := by decide +kernel
  have hBridge37 : (q11EdgeS005G021082P04LogY * q11EdgeS005G021082P04LogY) = N3.frac (412002823378387477041) (4746844381124116156654129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G021082P04LogY ^ 2) = (q11EdgeS005G021082P04LogY * q11EdgeS005G021082P04LogY) := pow_two q11EdgeS005G021082P04LogY
  have hBridge39 : (q11EdgeS005G021082P04LogY ^ 2) = N3.frac (412002823378387477041) (4746844381124116156654129) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4746844381124116156654129 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4746844381124116156654129 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4746844381124116156654129 - (412002823378387477041 : Int) * 1) * (4746844381124116156654129 : Int) = (4746432378300737769177088 : Int) * 1 * 4746844381124116156654129 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G021082P04LogY ^ 2)) = N3.frac (4746432378300737769177088) (4746844381124116156654129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (24924844771316096249867400611199117199967940660737169207290707626504479848026082691284243541659696222744299472907160799971460933421745346305207706096727990545433 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4746844381124116156654129 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (24922681416970863131305191188669859918646025674675532122937226210402241703643513513100110281905170993703695746631768769306606800334719265099150838019639555915776 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4746432378300737769177088 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (99277595309004878248704941646356851936706593893816576650681991944346480174543957371048424529273180201978816103766381219435822129009639 : Int) * 4746844381124116156654129 * (24922681416970863131305191188669859918646025674675532122937226210402241703643513513100110281905170993703695746631768769306606800334719265099150838019639555915776 : Int) = (99277595309004878248704941646356851936706593893816576650681991944346480174543957371048424529273180201978816103766381219435822129009639 : Int) * 24924844771316096249867400611199117199967940660737169207290707626504479848026082691284243541659696222744299472907160799971460933421745346305207706096727990545433 * (4746432378300737769177088 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G021082P04LogY) * q11EdgeS005G021082P04LogP6) / ((1 : Rat) - (q11EdgeS005G021082P04LogY ^ 2))) = N3.frac (99277595309004878248704941646356851936706593893816576650681991944346480174543957371048424529273180201978816103766381219435822129009639) (24922681416970863131305191188669859918646025674675532122937226210402241703643513513100110281905170993703695746631768769306606800334719265099150838019639555915776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (24922681416970863131305191188669859918646025674675532122937226210402241703643513513100110281905170993703695746631768769306606800334719265099150838019639555915776 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (12461340708485431565652595594334929959323012837337766061468613105201120851821756756550055140952585496851847873315884384653303400167359632549575419009819777957888 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (99277595309004878248704941646356851936706593893816576650681991944346480174543957371048424529273180201978816103766381219435822129009639 : Int) * (12461340708485431565652595594334929959323012837337766061468613105201120851821756756550055140952585496851847873315884384653303400167359632549575419009819777957888 : Int) = (99277595309004878248704941646356851936706593893816576650681991944346480174543957371048424529273180201978816103766381219435822129009639 : Int) * 1 * 24922681416970863131305191188669859918646025674675532122937226210402241703643513513100110281905170993703695746631768769306606800334719265099150838019639555915776 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G021082P04LogY) * q11EdgeS005G021082P04LogP6) / ((1 : Rat) - (q11EdgeS005G021082P04LogY ^ 2)))) = N3.frac (99277595309004878248704941646356851936706593893816576650681991944346480174543957371048424529273180201978816103766381219435822129009639) (12461340708485431565652595594334929959323012837337766061468613105201120851821756756550055140952585496851847873315884384653303400167359632549575419009819777957888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G021082P04LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G021082P04LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G021082P04LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G021082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((539606887549 : Int) * 1099511627776 - (1079213775097 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G021082P04LogUp - q11EdgeS005G021082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1079213775097 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1079213775097 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1079213775097 : Int) = (1 : Int) * 1099511627776 * (1079213775097 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G021082P04LogUp - q11EdgeS005G021082P04LogDown) / q11EdgeS005G021082P04LogDown) = N3.frac (1) (1079213775097) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2021567270061678454720994158878345291299119687116224852707243621020843915299374827119857536640579627367399072424602668753782301094626567145 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (12461340708485431565652595594334929959323012837337766061468613105201120851821756756550055140952585496851847873315884384653303400167359632549575419009819777957888 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (4797616172766891152776249303818948034339359942375039933665416045502431527951376351271771229266745416287961431226615488091521809064433458531586536318780614513786880 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-37668502698199902321061297710555998349782336396812403822323946507228059773162380093461221059022344429207570463160723457000337594460304424 : Int) * 12461340708485431565652595594334929959323012837337766061468613105201120851821756756550055140952585496851847873315884384653303400167359632549575419009819777957888 - (99277595309004878248704941646356851936706593893816576650681991944346480174543957371048424529273180201978816103766381219435822129009639 : Int) * 2021567270061678454720994158878345291299119687116224852707243621020843915299374827119857536640579627367399072424602668753782301094626567145) * (4797616172766891152776249303818948034339359942375039933665416045502431527951376351271771229266745416287961431226615488091521809064433458531586536318780614513786880 : Int) = (-89395500424422360081410264982850685785613612005685739654208222797808031606084044730866152890948078849201487468019506841920005769014938704940936866522707891629671 : Int) * 2021567270061678454720994158878345291299119687116224852707243621020843915299374827119857536640579627367399072424602668753782301094626567145 * 12461340708485431565652595594334929959323012837337766061468613105201120851821756756550055140952585496851847873315884384653303400167359632549575419009819777957888 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G021082P04LogY * q11EdgeS005G021082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082P04LogY) * q11EdgeS005G021082P04LogP6) / ((1 : Rat) - (q11EdgeS005G021082P04LogY ^ 2))))) = N3.frac (-89395500424422360081410264982850685785613612005685739654208222797808031606084044730866152890948078849201487468019506841920005769014938704940936866522707891629671) (4797616172766891152776249303818948034339359942375039933665416045502431527951376351271771229266745416287961431226615488091521809064433458531586536318780614513786880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G021082P04LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4797616172766891152776249303818948034339359942375039933665416045502431527951376351271771229266745416287961431226615488091521809064433458531586536318780614513786880 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (4797616172766891152776249303818948034339359942375039933665416045502431527951376351271771229266745416287961431226615488091521809064433458531586536318780614513786880 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-89395500424422360081410264982850685785613612005685739654208222797808031606084044730866152890948078849201487468019506841920005769014938704940936866522707891629671 : Int) * 1 + (0 : Int) * 4797616172766891152776249303818948034339359942375039933665416045502431527951376351271771229266745416287961431226615488091521809064433458531586536318780614513786880) * (4797616172766891152776249303818948034339359942375039933665416045502431527951376351271771229266745416287961431226615488091521809064433458531586536318780614513786880 : Int) = (-89395500424422360081410264982850685785613612005685739654208222797808031606084044730866152890948078849201487468019506841920005769014938704940936866522707891629671 : Int) * 4797616172766891152776249303818948034339359942375039933665416045502431527951376351271771229266745416287961431226615488091521809064433458531586536318780614513786880 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G021082P04LogY * q11EdgeS005G021082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082P04LogY) * q11EdgeS005G021082P04LogP6) / ((1 : Rat) - (q11EdgeS005G021082P04LogY ^ 2))))) + ((q11EdgeS005G021082P04LogK : Rat) * L2.lo)) = N3.frac (-89395500424422360081410264982850685785613612005685739654208222797808031606084044730866152890948078849201487468019506841920005769014938704940936866522707891629671) (4797616172766891152776249303818948034339359942375039933665416045502431527951376351271771229266745416287961431226615488091521809064433458531586536318780614513786880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2021567270061678454720994158878345291299119687116224852707243621020843915299374827119857536640579627367399072424602668753782301094626567145 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (12461340708485431565652595594334929959323012837337766061468613105201120851821756756550055140952585496851847873315884384653303400167359632549575419009819777957888 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (4797616172766891152776249303818948034339359942375039933665416045502431527951376351271771229266745416287961431226615488091521809064433458531586536318780614513786880 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-37668502698199902321061297710555998349782336396812403822323946507228059773162380093461221059022344429207570463160723457000337594460304424 : Int) * 12461340708485431565652595594334929959323012837337766061468613105201120851821756756550055140952585496851847873315884384653303400167359632549575419009819777957888 + (99277595309004878248704941646356851936706593893816576650681991944346480174543957371048424529273180201978816103766381219435822129009639 : Int) * 2021567270061678454720994158878345291299119687116224852707243621020843915299374827119857536640579627367399072424602668753782301094626567145) * (4797616172766891152776249303818948034339359942375039933665416045502431527951376351271771229266745416287961431226615488091521809064433458531586536318780614513786880 : Int) = (-89395500424422360081410188539102297851857360502880671959432231533730733367320023705732355744158344450354311760732619301571250245326538804827397900939668554207641 : Int) * 2021567270061678454720994158878345291299119687116224852707243621020843915299374827119857536640579627367399072424602668753782301094626567145 * 12461340708485431565652595594334929959323012837337766061468613105201120851821756756550055140952585496851847873315884384653303400167359632549575419009819777957888 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G021082P04LogY * q11EdgeS005G021082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082P04LogY) * q11EdgeS005G021082P04LogP6) / ((1 : Rat) - (q11EdgeS005G021082P04LogY ^ 2))))) = N3.frac (-89395500424422360081410188539102297851857360502880671959432231533730733367320023705732355744158344450354311760732619301571250245326538804827397900939668554207641) (4797616172766891152776249303818948034339359942375039933665416045502431527951376351271771229266745416287961431226615488091521809064433458531586536318780614513786880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4797616172766891152776249303818948034339359942375039933665416045502431527951376351271771229266745416287961431226615488091521809064433458531586536318780614513786880 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1079213775097 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (4797616172766891152776249303818948034339359942375039933665416045502431527951376351271771229266745416287961431226615488091521809064433458531586536318780614513786880 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-89395500424422360081410188539102297851857360502880671959432231533730733367320023705732355744158344450354311760732619301571250245326538804827397900939668554207641 : Int) * 1079213775097 + (1 : Int) * 4797616172766891152776249303818948034339359942375039933665416045502431527951376351271771229266745416287961431226615488091521809064433458531586536318780614513786880) * (4797616172766891152776249303818948034339359942375039933665416045502431527951376351271771229266745416287961431226615488091521809064433458531586536318780614513786880 : Int) = (-89395500419976886641881787199764320652758725715693312005638215127530398819050382617460274371114918150424501223246874358137315454623528982360814294042760732168601 : Int) * 4797616172766891152776249303818948034339359942375039933665416045502431527951376351271771229266745416287961431226615488091521809064433458531586536318780614513786880 * 1079213775097 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G021082P04LogY * q11EdgeS005G021082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082P04LogY) * q11EdgeS005G021082P04LogP6) / ((1 : Rat) - (q11EdgeS005G021082P04LogY ^ 2))))) + ((q11EdgeS005G021082P04LogUp - q11EdgeS005G021082P04LogDown) / q11EdgeS005G021082P04LogDown)) = N3.frac (-89395500419976886641881787199764320652758725715693312005638215127530398819050382617460274371114918150424501223246874358137315454623528982360814294042760732168601) (4797616172766891152776249303818948034339359942375039933665416045502431527951376351271771229266745416287961431226615488091521809064433458531586536318780614513786880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G021082P04LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4797616172766891152776249303818948034339359942375039933665416045502431527951376351271771229266745416287961431226615488091521809064433458531586536318780614513786880 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (4797616172766891152776249303818948034339359942375039933665416045502431527951376351271771229266745416287961431226615488091521809064433458531586536318780614513786880 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-89395500419976886641881787199764320652758725715693312005638215127530398819050382617460274371114918150424501223246874358137315454623528982360814294042760732168601 : Int) * 1 + (0 : Int) * 4797616172766891152776249303818948034339359942375039933665416045502431527951376351271771229266745416287961431226615488091521809064433458531586536318780614513786880) * (4797616172766891152776249303818948034339359942375039933665416045502431527951376351271771229266745416287961431226615488091521809064433458531586536318780614513786880 : Int) = (-89395500419976886641881787199764320652758725715693312005638215127530398819050382617460274371114918150424501223246874358137315454623528982360814294042760732168601 : Int) * 4797616172766891152776249303818948034339359942375039933665416045502431527951376351271771229266745416287961431226615488091521809064433458531586536318780614513786880 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G021082P04LogY * q11EdgeS005G021082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082P04LogY) * q11EdgeS005G021082P04LogP6) / ((1 : Rat) - (q11EdgeS005G021082P04LogY ^ 2))))) + ((q11EdgeS005G021082P04LogUp - q11EdgeS005G021082P04LogDown) / q11EdgeS005G021082P04LogDown)) + ((q11EdgeS005G021082P04LogK : Rat) * L2.hi)) = N3.frac (-89395500419976886641881787199764320652758725715693312005638215127530398819050382617460274371114918150424501223246874358137315454623528982360814294042760732168601) (4797616172766891152776249303818948034339359942375039933665416045502431527951376351271771229266745416287961431226615488091521809064433458531586536318780614513786880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4797616172766891152776249303818948034339359942375039933665416045502431527951376351271771229266745416287961431226615488091521809064433458531586536318780614513786880 : Nat) := by decide +kernel
  have hInt114 : (-20487548118 : Int) * 4797616172766891152776249303818948034339359942375039933665416045502431527951376351271771229266745416287961431226615488091521809064433458531586536318780614513786880 ≤ (-89395500424422360081410264982850685785613612005685739654208222797808031606084044730866152890948078849201487468019506841920005769014938704940936866522707891629671 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-89395500424422360081410264982850685785613612005685739654208222797808031606084044730866152890948078849201487468019506841920005769014938704940936866522707891629671 : Int) * 1099511627776 < ((-20487548118 : Int)+1) * 4797616172766891152776249303818948034339359942375039933665416045502431527951376351271771229266745416287961431226615488091521809064433458531586536318780614513786880 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G021082P04LogY * q11EdgeS005G021082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082P04LogY) * q11EdgeS005G021082P04LogP6) / ((1 : Rat) - (q11EdgeS005G021082P04LogY ^ 2))))) + ((q11EdgeS005G021082P04LogK : Rat) * L2.lo))) = N3.frac (-20487548118) 1099511627776 := root129_rdn_cert (-20487548118 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4797616172766891152776249303818948034339359942375039933665416045502431527951376351271771229266745416287961431226615488091521809064433458531586536318780614513786880 : Nat) := by decide +kernel
  have hInt118 : ((-20487548116 : Int)-1) * 4797616172766891152776249303818948034339359942375039933665416045502431527951376351271771229266745416287961431226615488091521809064433458531586536318780614513786880 < (-89395500419976886641881787199764320652758725715693312005638215127530398819050382617460274371114918150424501223246874358137315454623528982360814294042760732168601 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-89395500419976886641881787199764320652758725715693312005638215127530398819050382617460274371114918150424501223246874358137315454623528982360814294042760732168601 : Int) * 1099511627776 ≤ (-20487548116 : Int) * 4797616172766891152776249303818948034339359942375039933665416045502431527951376351271771229266745416287961431226615488091521809064433458531586536318780614513786880 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G021082P04LogY * q11EdgeS005G021082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082P04LogY) * q11EdgeS005G021082P04LogP6) / ((1 : Rat) - (q11EdgeS005G021082P04LogY ^ 2))))) + ((q11EdgeS005G021082P04LogUp - q11EdgeS005G021082P04LogDown) / q11EdgeS005G021082P04LogDown)) + ((q11EdgeS005G021082P04LogK : Rat) * L2.hi))) = N3.frac (-20487548116) 1099511627776 := root129_rup_cert (-20487548116 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G021082P04LogPositive.lo = N3.frac (-10243774059) (549755813888) := by simp only [q11EdgeS005G021082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G021082P04LogPositive.hi = N3.frac (-5121887029) (274877906944) := by simp only [q11EdgeS005G021082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-20487548118 : Int) * 549755813888 = (-10243774059 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G021082P04LogY * q11EdgeS005G021082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082P04LogY) * q11EdgeS005G021082P04LogP6) / ((1 : Rat) - (q11EdgeS005G021082P04LogY ^ 2))))) + ((q11EdgeS005G021082P04LogK : Rat) * L2.lo))) = q11EdgeS005G021082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-20487548116 : Int) * 274877906944 = (-5121887029 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G021082P04LogY * q11EdgeS005G021082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082P04LogY) * q11EdgeS005G021082P04LogP6) / ((1 : Rat) - (q11EdgeS005G021082P04LogY ^ 2))))) + ((q11EdgeS005G021082P04LogUp - q11EdgeS005G021082P04LogDown) / q11EdgeS005G021082P04LogDown)) + ((q11EdgeS005G021082P04LogK : Rat) * L2.hi))) = q11EdgeS005G021082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G021082P04LogValue : QI := ⟨((-10243774059 : Rat) / 549755813888), ((-5121887029 : Rat) / 274877906944)⟩
theorem q11EdgeS005G021082P04LogValue_exact : logI q11EdgeS005G021082P04LogArgument = q11EdgeS005G021082P04LogValue := by
  refine q11LogI082_exact q11EdgeS005G021082P04LogArgument q11EdgeS005G021082P04LogK q11EdgeS005G021082P04LogPositive q11EdgeS005G021082P04LogValue q11EdgeS005G021082P04LogK_exact q11EdgeS005G021082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P04LogArgument = N3.frac (662992838721917083269948018891404706827078921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (675462408030653980970098047889188498025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 675462408030653980970098047889188498025000000 < (662992838721917083269948018891404706827078921 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G021082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082P04LogPositive.lo = N3.frac (-10243774059) (549755813888) := by simp only [q11EdgeS005G021082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G021082P04LogPositive.hi = N3.frac (-5121887029) (274877906944) := by simp only [q11EdgeS005G021082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G021082P04LogValue.lo = N3.frac (-10243774059) (549755813888) := by simp only [q11EdgeS005G021082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G021082P04LogValue.hi = N3.frac (-5121887029) (274877906944) := by simp only [q11EdgeS005G021082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-10243774059 : Int) * 549755813888 = (-10243774059 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G021082P04LogPositive.lo = q11EdgeS005G021082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-5121887029 : Int) * 274877906944 = (-5121887029 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G021082P04LogPositive.hi = q11EdgeS005G021082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G021082P04AtanMagnitude : Rat := ((10612891604942460094589 : Rat) / 23459739352850000000000)
def q11EdgeS005G021082P04AtanReduced : Rat := ((10612891604942460094589 : Rat) / 23459739352850000000000)
def q11EdgeS005G021082P04AtanRatio : Rat := ((-2233956142965079810822 : Rat) / 57532370310642460094589)
def q11EdgeS005G021082P04AtanDown : Rat := ((-42693543511 : Rat) / 1099511627776)
def q11EdgeS005G021082P04AtanUp : Rat := ((-21346771755 : Rat) / 549755813888)
def q11EdgeS005G021082P04AtanIndex : Nat := 2
theorem q11EdgeS005G021082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G021082P04AtanArgument = q11EdgeS005G021082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G021082P04AtanArgument = N3.frac (-10612891604942460094589) (23459739352850000000000) := by simp only [q11EdgeS005G021082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-10612891604942460094589 : Int) * 1 < (0 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G021082P04AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G021082P04AtanArgument) = N3.frac (10612891604942460094589) (23459739352850000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-10612891604942460094589) (23459739352850000000000))
  have hBridge8 : q11EdgeS005G021082P04AtanMagnitude = N3.frac (10612891604942460094589) (23459739352850000000000) := by simp only [q11EdgeS005G021082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (10612891604942460094589 : Int) * 23459739352850000000000 = (10612891604942460094589 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G021082P04AtanArgument) = q11EdgeS005G021082P04AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G021082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G021082P04AtanMagnitude = q11EdgeS005G021082P04AtanReduced := by
  have hBridge1 : q11EdgeS005G021082P04AtanMagnitude = N3.frac (10612891604942460094589) (23459739352850000000000) := by simp only [q11EdgeS005G021082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (10612891604942460094589 : Int) * 1 ≤ (1 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G021082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G021082P04AtanReduced = N3.frac (10612891604942460094589) (23459739352850000000000) := by simp only [q11EdgeS005G021082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10612891604942460094589 : Int) * 23459739352850000000000 = (10612891604942460094589 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G021082P04AtanMagnitude = q11EdgeS005G021082P04AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G021082P04AtanIndex_exact : atIdx q11EdgeS005G021082P04AtanReduced = q11EdgeS005G021082P04AtanIndex := by
  have hBridge1 : q11EdgeS005G021082P04AtanReduced = N3.frac (10612891604942460094589) (23459739352850000000000) := by simp only [q11EdgeS005G021082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 23459739352850000000000 ≤ (10612891604942460094589 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G021082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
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
  have hInt24 : (3 : Int) * 23459739352850000000000 ≤ (10612891604942460094589 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G021082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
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
  have hInt36 : (10612891604942460094589 : Int) * 8 < (5 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G021082P04AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G021082P04AtanIndex]
theorem q11EdgeS005G021082P04AtanRatio_exact : (q11EdgeS005G021082P04AtanReduced - (q11EdgeS005G021082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G021082P04AtanReduced * ((q11EdgeS005G021082P04AtanIndex : Rat) / 4)) = q11EdgeS005G021082P04AtanRatio := by
  have hBridge1 : q11EdgeS005G021082P04AtanReduced = N3.frac (10612891604942460094589) (23459739352850000000000) := by simp only [q11EdgeS005G021082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G021082P04AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G021082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G021082P04AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G021082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((10612891604942460094589 : Int) * 2 - (1 : Int) * 23459739352850000000000) * (23459739352850000000000 : Int) = (-1116978071482539905411 : Int) * 23459739352850000000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G021082P04AtanReduced - ((q11EdgeS005G021082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1116978071482539905411) (23459739352850000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (46919478705700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10612891604942460094589 : Int) * (1 : Int) * (46919478705700000000000 : Int) = (10612891604942460094589 : Int) * 23459739352850000000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082P04AtanReduced * ((q11EdgeS005G021082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (10612891604942460094589) (46919478705700000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (46919478705700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (46919478705700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 46919478705700000000000 + (10612891604942460094589 : Int) * 1) * (46919478705700000000000 : Int) = (57532370310642460094589 : Int) * 1 * 46919478705700000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G021082P04AtanReduced * ((q11EdgeS005G021082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (57532370310642460094589) (46919478705700000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (46919478705700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (57532370310642460094589 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (57532370310642460094589 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-1116978071482539905411 : Int) * 46919478705700000000000 * (57532370310642460094589 : Int) = (-2233956142965079810822 : Int) * 23459739352850000000000 * (57532370310642460094589 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G021082P04AtanReduced - ((q11EdgeS005G021082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G021082P04AtanReduced * ((q11EdgeS005G021082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2233956142965079810822) (57532370310642460094589) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G021082P04AtanRatio = N3.frac (-2233956142965079810822) (57532370310642460094589) := by simp only [q11EdgeS005G021082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (57532370310642460094589 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (57532370310642460094589 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-2233956142965079810822 : Int) * 57532370310642460094589 = (-2233956142965079810822 : Int) * 57532370310642460094589 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G021082P04AtanReduced - ((q11EdgeS005G021082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G021082P04AtanReduced * ((q11EdgeS005G021082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G021082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G021082P04AtanDown_exact : rdn q11EdgeS005G021082P04AtanRatio = q11EdgeS005G021082P04AtanDown := by
  have hBridge1 : q11EdgeS005G021082P04AtanRatio = N3.frac (-2233956142965079810822) (57532370310642460094589) := by simp only [q11EdgeS005G021082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (57532370310642460094589 : Nat) := by decide +kernel
  have hInt3 : (-42693543511 : Int) * 57532370310642460094589 ≤ (-2233956142965079810822 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-2233956142965079810822 : Int) * 1099511627776 < ((-42693543511 : Int)+1) * 57532370310642460094589 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G021082P04AtanRatio) = N3.frac (-42693543511) 1099511627776 := root129_rdn_cert (-42693543511 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G021082P04AtanDown = N3.frac (-42693543511) (1099511627776) := by simp only [q11EdgeS005G021082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-42693543511 : Int) * 1099511627776 = (-42693543511 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G021082P04AtanRatio) = q11EdgeS005G021082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G021082P04AtanUp_exact : rup q11EdgeS005G021082P04AtanRatio = q11EdgeS005G021082P04AtanUp := by
  have hBridge1 : q11EdgeS005G021082P04AtanRatio = N3.frac (-2233956142965079810822) (57532370310642460094589) := by simp only [q11EdgeS005G021082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (57532370310642460094589 : Nat) := by decide +kernel
  have hInt3 : ((-42693543510 : Int)-1) * 57532370310642460094589 < (-2233956142965079810822 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-2233956142965079810822 : Int) * 1099511627776 ≤ (-42693543510 : Int) * 57532370310642460094589 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G021082P04AtanRatio) = N3.frac (-42693543510) 1099511627776 := root129_rup_cert (-42693543510 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G021082P04AtanUp = N3.frac (-21346771755) (549755813888) := by simp only [q11EdgeS005G021082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-42693543510 : Int) * 549755813888 = (-21346771755 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G021082P04AtanRatio) = q11EdgeS005G021082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G021082P04AtanH0 : Rat := ((8943003076401362229690241139406087149037787407912433790964506635052194328553581962040775124853858757383612135461318956041173 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G021082P04AtanH1 : Rat := ((2464835620414667111067148054407166955973142974578154953251579703766032977193681306096120950342546427 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G021082P04AtanH2 : Rat := ((1223107912250256933951851095320506744310615484879927917865643486371277584693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G021082P04AtanH3 : Rat := ((144519197606897928274853017138361564299428588893215 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G021082P04AtanH4 : Rat := ((13281779367843190069903847 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G021082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G021082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G021082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G021082P04AtanP1 : Rat := ((1822738657525650207121 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G021082P04AtanP2 : Rat := ((3322376213638409554435314893240350199108641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G021082P04AtanP3 : Rat := ((6055823559442427459700307989166962897961612978431167731230832561 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G021082P04AtanP4 : Rat := ((11038183704950294805023204456127045276492483549423440888185009722792389372950920866881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G021082P04AtanP5 : Rat := ((20119724147882608155408842161467883662226414642548694459003348732661492658026851896186080587460678519259601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G021082P04AtanP6 : Rat := ((36672998983097951748399038457803289053729207027923189256160053849177316467663330768464955474491653055259896780187861853217818721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G021082P04AtanH6_exact : hsum (-q11EdgeS005G021082P04AtanDown ^ 2) 6 0 = q11EdgeS005G021082P04AtanH6 := by
  have hBridge1 : q11EdgeS005G021082P04AtanDown = N3.frac (-42693543511) (1099511627776) := by simp only [q11EdgeS005G021082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42693543511 : Int) * (-42693543511 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1822738657525650207121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082P04AtanDown * q11EdgeS005G021082P04AtanDown) = N3.frac (1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P04AtanDown ^ 2) = (q11EdgeS005G021082P04AtanDown * q11EdgeS005G021082P04AtanDown) := pow_two q11EdgeS005G021082P04AtanDown
  have hBridge8 : (q11EdgeS005G021082P04AtanDown ^ 2) = N3.frac (1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P04AtanDown ^ 2)) = N3.frac (-1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G021082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G021082P04AtanH5_exact : hsum (-q11EdgeS005G021082P04AtanDown ^ 2) 5 1 = q11EdgeS005G021082P04AtanH5 := by
  have hBridge1 : q11EdgeS005G021082P04AtanDown = N3.frac (-42693543511) (1099511627776) := by simp only [q11EdgeS005G021082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42693543511 : Int) * (-42693543511 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1822738657525650207121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082P04AtanDown * q11EdgeS005G021082P04AtanDown) = N3.frac (1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P04AtanDown ^ 2) = (q11EdgeS005G021082P04AtanDown * q11EdgeS005G021082P04AtanDown) := pow_two q11EdgeS005G021082P04AtanDown
  have hBridge8 : (q11EdgeS005G021082P04AtanDown ^ 2) = N3.frac (1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P04AtanDown ^ 2)) = N3.frac (-1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1822738657525650207121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P04AtanDown ^ 2)) * q11EdgeS005G021082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G021082P04AtanDown ^ 2)) * q11EdgeS005G021082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G021082P04AtanDown ^ 2)) * q11EdgeS005G021082P04AtanH6)) = q11EdgeS005G021082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P04AtanDown ^ 2) 5 0 q11EdgeS005G021082P04AtanH6 q11EdgeS005G021082P04AtanH5 q11EdgeS005G021082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_abe112ceed0a8ae5 : q11EdgeS005G021082P04AtanH4 = N3.frac (13281779367843190069903847) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G021082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P04AtanH4_exact : hsum (-q11EdgeS005G021082P04AtanDown ^ 2) 4 2 = q11EdgeS005G021082P04AtanH4 := by
  have hBridge1 : q11EdgeS005G021082P04AtanDown = N3.frac (-42693543511) (1099511627776) := by simp only [q11EdgeS005G021082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42693543511 : Int) * (-42693543511 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1822738657525650207121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082P04AtanDown * q11EdgeS005G021082P04AtanDown) = N3.frac (1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P04AtanDown ^ 2) = (q11EdgeS005G021082P04AtanDown * q11EdgeS005G021082P04AtanDown) := pow_two q11EdgeS005G021082P04AtanDown
  have hBridge8 : (q11EdgeS005G021082P04AtanDown ^ 2) = N3.frac (1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P04AtanDown ^ 2)) = N3.frac (-1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P04AtanH4 = N3.frac (13281779367843190069903847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_abe112ceed0a8ae5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1822738657525650207121 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1822738657525650207121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P04AtanDown ^ 2)) * q11EdgeS005G021082P04AtanH5) = N3.frac (-1822738657525650207121) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1822738657525650207121 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13281779367843190069903847 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G021082P04AtanDown ^ 2)) * q11EdgeS005G021082P04AtanH5)) = N3.frac (13281779367843190069903847) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13281779367843190069903847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13281779367843190069903847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G021082P04AtanDown ^ 2)) * q11EdgeS005G021082P04AtanH5)) = q11EdgeS005G021082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P04AtanDown ^ 2) 4 1 q11EdgeS005G021082P04AtanH5 q11EdgeS005G021082P04AtanH4 q11EdgeS005G021082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_658e54da86693fb5 : q11EdgeS005G021082P04AtanH3 = N3.frac (144519197606897928274853017138361564299428588893215) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G021082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P04AtanH3_exact : hsum (-q11EdgeS005G021082P04AtanDown ^ 2) 3 3 = q11EdgeS005G021082P04AtanH3 := by
  have hBridge1 : q11EdgeS005G021082P04AtanDown = N3.frac (-42693543511) (1099511627776) := by simp only [q11EdgeS005G021082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42693543511 : Int) * (-42693543511 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1822738657525650207121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082P04AtanDown * q11EdgeS005G021082P04AtanDown) = N3.frac (1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P04AtanDown ^ 2) = (q11EdgeS005G021082P04AtanDown * q11EdgeS005G021082P04AtanDown) := pow_two q11EdgeS005G021082P04AtanDown
  have hBridge8 : (q11EdgeS005G021082P04AtanDown ^ 2) = N3.frac (1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P04AtanDown ^ 2)) = N3.frac (-1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P04AtanH3 = N3.frac (144519197606897928274853017138361564299428588893215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_658e54da86693fb5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P04AtanH4 = N3.frac (13281779367843190069903847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_abe112ceed0a8ae5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1822738657525650207121 : Int) * (13281779367843190069903847 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-24209212694494375330254471507207806644104694487 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P04AtanDown ^ 2)) * q11EdgeS005G021082P04AtanH4) = N3.frac (-24209212694494375330254471507207806644104694487) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-24209212694494375330254471507207806644104694487 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144519197606897928274853017138361564299428588893215 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G021082P04AtanDown ^ 2)) * q11EdgeS005G021082P04AtanH4)) = N3.frac (144519197606897928274853017138361564299428588893215) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144519197606897928274853017138361564299428588893215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144519197606897928274853017138361564299428588893215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G021082P04AtanDown ^ 2)) * q11EdgeS005G021082P04AtanH4)) = q11EdgeS005G021082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P04AtanDown ^ 2) 3 2 q11EdgeS005G021082P04AtanH4 q11EdgeS005G021082P04AtanH3 q11EdgeS005G021082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bececcf47d8129d3 : q11EdgeS005G021082P04AtanH2 = N3.frac (1223107912250256933951851095320506744310615484879927917865643486371277584693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G021082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P04AtanH2_exact : hsum (-q11EdgeS005G021082P04AtanDown ^ 2) 2 4 = q11EdgeS005G021082P04AtanH2 := by
  have hBridge1 : q11EdgeS005G021082P04AtanDown = N3.frac (-42693543511) (1099511627776) := by simp only [q11EdgeS005G021082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42693543511 : Int) * (-42693543511 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1822738657525650207121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082P04AtanDown * q11EdgeS005G021082P04AtanDown) = N3.frac (1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P04AtanDown ^ 2) = (q11EdgeS005G021082P04AtanDown * q11EdgeS005G021082P04AtanDown) := pow_two q11EdgeS005G021082P04AtanDown
  have hBridge8 : (q11EdgeS005G021082P04AtanDown ^ 2) = N3.frac (1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P04AtanDown ^ 2)) = N3.frac (-1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P04AtanH2 = N3.frac (1223107912250256933951851095320506744310615484879927917865643486371277584693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bececcf47d8129d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P04AtanH3 = N3.frac (144519197606897928274853017138361564299428588893215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_658e54da86693fb5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1822738657525650207121 : Int) * (144519197606897928274853017138361564299428588893215 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-263420728232681289874814538867157431566171130975204022525922224901584015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P04AtanDown ^ 2)) * q11EdgeS005G021082P04AtanH3) = N3.frac (-263420728232681289874814538867157431566171130975204022525922224901584015) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-263420728232681289874814538867157431566171130975204022525922224901584015 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223107912250256933951851095320506744310615484879927917865643486371277584693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G021082P04AtanDown ^ 2)) * q11EdgeS005G021082P04AtanH3)) = N3.frac (1223107912250256933951851095320506744310615484879927917865643486371277584693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223107912250256933951851095320506744310615484879927917865643486371277584693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223107912250256933951851095320506744310615484879927917865643486371277584693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G021082P04AtanDown ^ 2)) * q11EdgeS005G021082P04AtanH3)) = q11EdgeS005G021082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P04AtanDown ^ 2) 2 3 q11EdgeS005G021082P04AtanH3 q11EdgeS005G021082P04AtanH2 q11EdgeS005G021082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2ceb39c5bc06e815 : q11EdgeS005G021082P04AtanH1 = N3.frac (2464835620414667111067148054407166955973142974578154953251579703766032977193681306096120950342546427) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G021082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P04AtanH1_exact : hsum (-q11EdgeS005G021082P04AtanDown ^ 2) 1 5 = q11EdgeS005G021082P04AtanH1 := by
  have hBridge1 : q11EdgeS005G021082P04AtanDown = N3.frac (-42693543511) (1099511627776) := by simp only [q11EdgeS005G021082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42693543511 : Int) * (-42693543511 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1822738657525650207121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082P04AtanDown * q11EdgeS005G021082P04AtanDown) = N3.frac (1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P04AtanDown ^ 2) = (q11EdgeS005G021082P04AtanDown * q11EdgeS005G021082P04AtanDown) := pow_two q11EdgeS005G021082P04AtanDown
  have hBridge8 : (q11EdgeS005G021082P04AtanDown ^ 2) = N3.frac (1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P04AtanDown ^ 2)) = N3.frac (-1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P04AtanH1 = N3.frac (2464835620414667111067148054407166955973142974578154953251579703766032977193681306096120950342546427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2ceb39c5bc06e815
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P04AtanH2 = N3.frac (1223107912250256933951851095320506744310615484879927917865643486371277584693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bececcf47d8129d3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1822738657525650207121 : Int) * (1223107912250256933951851095320506744310615484879927917865643486371277584693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2229406073984034099102016218665736392980748743778996037253353268630806082958529180400260069198853 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P04AtanDown ^ 2)) * q11EdgeS005G021082P04AtanH2) = N3.frac (-2229406073984034099102016218665736392980748743778996037253353268630806082958529180400260069198853) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2229406073984034099102016218665736392980748743778996037253353268630806082958529180400260069198853 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464835620414667111067148054407166955973142974578154953251579703766032977193681306096120950342546427 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G021082P04AtanDown ^ 2)) * q11EdgeS005G021082P04AtanH2)) = N3.frac (2464835620414667111067148054407166955973142974578154953251579703766032977193681306096120950342546427) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464835620414667111067148054407166955973142974578154953251579703766032977193681306096120950342546427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464835620414667111067148054407166955973142974578154953251579703766032977193681306096120950342546427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G021082P04AtanDown ^ 2)) * q11EdgeS005G021082P04AtanH2)) = q11EdgeS005G021082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P04AtanDown ^ 2) 1 4 q11EdgeS005G021082P04AtanH2 q11EdgeS005G021082P04AtanH1 q11EdgeS005G021082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8b7b3f81560399f4 : q11EdgeS005G021082P04AtanH0 = N3.frac (8943003076401362229690241139406087149037787407912433790964506635052194328553581962040775124853858757383612135461318956041173) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G021082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P04AtanH0_exact : hsum (-q11EdgeS005G021082P04AtanDown ^ 2) 0 6 = q11EdgeS005G021082P04AtanH0 := by
  have hBridge1 : q11EdgeS005G021082P04AtanDown = N3.frac (-42693543511) (1099511627776) := by simp only [q11EdgeS005G021082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42693543511 : Int) * (-42693543511 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1822738657525650207121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082P04AtanDown * q11EdgeS005G021082P04AtanDown) = N3.frac (1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P04AtanDown ^ 2) = (q11EdgeS005G021082P04AtanDown * q11EdgeS005G021082P04AtanDown) := pow_two q11EdgeS005G021082P04AtanDown
  have hBridge8 : (q11EdgeS005G021082P04AtanDown ^ 2) = N3.frac (1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P04AtanDown ^ 2)) = N3.frac (-1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P04AtanH0 = N3.frac (8943003076401362229690241139406087149037787407912433790964506635052194328553581962040775124853858757383612135461318956041173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8b7b3f81560399f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P04AtanH1 = N3.frac (2464835620414667111067148054407166955973142974578154953251579703766032977193681306096120950342546427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2ceb39c5bc06e815
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1822738657525650207121 : Int) * (2464835620414667111067148054407166955973142974578154953251579703766032977193681306096120950342546427 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-4492751169776033467518791584348995514643164240825680993728035361149681734772777350946024261818828541792355424251108506667 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P04AtanDown ^ 2)) * q11EdgeS005G021082P04AtanH1) = N3.frac (-4492751169776033467518791584348995514643164240825680993728035361149681734772777350946024261818828541792355424251108506667) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-4492751169776033467518791584348995514643164240825680993728035361149681734772777350946024261818828541792355424251108506667 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8943003076401362229690241139406087149037787407912433790964506635052194328553581962040775124853858757383612135461318956041173 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G021082P04AtanDown ^ 2)) * q11EdgeS005G021082P04AtanH1)) = N3.frac (8943003076401362229690241139406087149037787407912433790964506635052194328553581962040775124853858757383612135461318956041173) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8943003076401362229690241139406087149037787407912433790964506635052194328553581962040775124853858757383612135461318956041173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8943003076401362229690241139406087149037787407912433790964506635052194328553581962040775124853858757383612135461318956041173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G021082P04AtanDown ^ 2)) * q11EdgeS005G021082P04AtanH1)) = q11EdgeS005G021082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P04AtanDown ^ 2) 0 5 q11EdgeS005G021082P04AtanH1 q11EdgeS005G021082P04AtanH0 q11EdgeS005G021082P04AtanH1_exact hBridge33
theorem q11EdgeS005G021082P04AtanP0_exact : (q11EdgeS005G021082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G021082P04AtanP0 := by
  have hBridge1 : q11EdgeS005G021082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G021082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3159007175fde239 : q11EdgeS005G021082P04AtanP1 = N3.frac (1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G021082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P04AtanP1_exact : (q11EdgeS005G021082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G021082P04AtanP1 := by
  have hBridge1 : q11EdgeS005G021082P04AtanP1 = N3.frac (1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3159007175fde239
  have hBridge2 : q11EdgeS005G021082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P04AtanDown = N3.frac (-42693543511) (1099511627776) := by simp only [q11EdgeS005G021082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42693543511 : Int) * (-42693543511 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1822738657525650207121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082P04AtanDown * q11EdgeS005G021082P04AtanDown) = N3.frac (1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P04AtanDown ^ 2) = (q11EdgeS005G021082P04AtanDown * q11EdgeS005G021082P04AtanDown) := pow_two q11EdgeS005G021082P04AtanDown
  have hBridge10 : (q11EdgeS005G021082P04AtanDown ^ 2) = N3.frac (1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1822738657525650207121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1822738657525650207121 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P04AtanP0 * (q11EdgeS005G021082P04AtanDown ^ 2)) = N3.frac (1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1822738657525650207121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1822738657525650207121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P04AtanP0 * (q11EdgeS005G021082P04AtanDown ^ 2)) = q11EdgeS005G021082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P04AtanDown ^ 2) 0 q11EdgeS005G021082P04AtanP0 q11EdgeS005G021082P04AtanP1 q11EdgeS005G021082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_edf194c112dd5e3f : q11EdgeS005G021082P04AtanP2 = N3.frac (3322376213638409554435314893240350199108641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G021082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P04AtanP2_exact : (q11EdgeS005G021082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G021082P04AtanP2 := by
  have hBridge1 : q11EdgeS005G021082P04AtanP2 = N3.frac (3322376213638409554435314893240350199108641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_edf194c112dd5e3f
  have hBridge2 : q11EdgeS005G021082P04AtanP1 = N3.frac (1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3159007175fde239
  have hBridge3 : q11EdgeS005G021082P04AtanDown = N3.frac (-42693543511) (1099511627776) := by simp only [q11EdgeS005G021082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42693543511 : Int) * (-42693543511 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1822738657525650207121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082P04AtanDown * q11EdgeS005G021082P04AtanDown) = N3.frac (1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P04AtanDown ^ 2) = (q11EdgeS005G021082P04AtanDown * q11EdgeS005G021082P04AtanDown) := pow_two q11EdgeS005G021082P04AtanDown
  have hBridge10 : (q11EdgeS005G021082P04AtanDown ^ 2) = N3.frac (1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1822738657525650207121 : Int) * (1822738657525650207121 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3322376213638409554435314893240350199108641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P04AtanP1 * (q11EdgeS005G021082P04AtanDown ^ 2)) = N3.frac (3322376213638409554435314893240350199108641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3322376213638409554435314893240350199108641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3322376213638409554435314893240350199108641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P04AtanP1 * (q11EdgeS005G021082P04AtanDown ^ 2)) = q11EdgeS005G021082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P04AtanDown ^ 2) 1 q11EdgeS005G021082P04AtanP1 q11EdgeS005G021082P04AtanP2 q11EdgeS005G021082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f693f633c25babef : q11EdgeS005G021082P04AtanP3 = N3.frac (6055823559442427459700307989166962897961612978431167731230832561) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G021082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P04AtanP3_exact : (q11EdgeS005G021082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G021082P04AtanP3 := by
  have hBridge1 : q11EdgeS005G021082P04AtanP3 = N3.frac (6055823559442427459700307989166962897961612978431167731230832561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f693f633c25babef
  have hBridge2 : q11EdgeS005G021082P04AtanP2 = N3.frac (3322376213638409554435314893240350199108641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_edf194c112dd5e3f
  have hBridge3 : q11EdgeS005G021082P04AtanDown = N3.frac (-42693543511) (1099511627776) := by simp only [q11EdgeS005G021082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42693543511 : Int) * (-42693543511 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1822738657525650207121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082P04AtanDown * q11EdgeS005G021082P04AtanDown) = N3.frac (1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P04AtanDown ^ 2) = (q11EdgeS005G021082P04AtanDown * q11EdgeS005G021082P04AtanDown) := pow_two q11EdgeS005G021082P04AtanDown
  have hBridge10 : (q11EdgeS005G021082P04AtanDown ^ 2) = N3.frac (1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3322376213638409554435314893240350199108641 : Int) * (1822738657525650207121 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6055823559442427459700307989166962897961612978431167731230832561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P04AtanP2 * (q11EdgeS005G021082P04AtanDown ^ 2)) = N3.frac (6055823559442427459700307989166962897961612978431167731230832561) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6055823559442427459700307989166962897961612978431167731230832561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6055823559442427459700307989166962897961612978431167731230832561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P04AtanP2 * (q11EdgeS005G021082P04AtanDown ^ 2)) = q11EdgeS005G021082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P04AtanDown ^ 2) 2 q11EdgeS005G021082P04AtanP2 q11EdgeS005G021082P04AtanP3 q11EdgeS005G021082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d96ae263afbd5d47 : q11EdgeS005G021082P04AtanP4 = N3.frac (11038183704950294805023204456127045276492483549423440888185009722792389372950920866881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G021082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P04AtanP4_exact : (q11EdgeS005G021082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G021082P04AtanP4 := by
  have hBridge1 : q11EdgeS005G021082P04AtanP4 = N3.frac (11038183704950294805023204456127045276492483549423440888185009722792389372950920866881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d96ae263afbd5d47
  have hBridge2 : q11EdgeS005G021082P04AtanP3 = N3.frac (6055823559442427459700307989166962897961612978431167731230832561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f693f633c25babef
  have hBridge3 : q11EdgeS005G021082P04AtanDown = N3.frac (-42693543511) (1099511627776) := by simp only [q11EdgeS005G021082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42693543511 : Int) * (-42693543511 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1822738657525650207121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082P04AtanDown * q11EdgeS005G021082P04AtanDown) = N3.frac (1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P04AtanDown ^ 2) = (q11EdgeS005G021082P04AtanDown * q11EdgeS005G021082P04AtanDown) := pow_two q11EdgeS005G021082P04AtanDown
  have hBridge10 : (q11EdgeS005G021082P04AtanDown ^ 2) = N3.frac (1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6055823559442427459700307989166962897961612978431167731230832561 : Int) * (1822738657525650207121 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (11038183704950294805023204456127045276492483549423440888185009722792389372950920866881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P04AtanP3 * (q11EdgeS005G021082P04AtanDown ^ 2)) = N3.frac (11038183704950294805023204456127045276492483549423440888185009722792389372950920866881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11038183704950294805023204456127045276492483549423440888185009722792389372950920866881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (11038183704950294805023204456127045276492483549423440888185009722792389372950920866881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P04AtanP3 * (q11EdgeS005G021082P04AtanDown ^ 2)) = q11EdgeS005G021082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P04AtanDown ^ 2) 3 q11EdgeS005G021082P04AtanP3 q11EdgeS005G021082P04AtanP4 q11EdgeS005G021082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0a112d4821b7eb84 : q11EdgeS005G021082P04AtanP5 = N3.frac (20119724147882608155408842161467883662226414642548694459003348732661492658026851896186080587460678519259601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G021082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P04AtanP5_exact : (q11EdgeS005G021082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G021082P04AtanP5 := by
  have hBridge1 : q11EdgeS005G021082P04AtanP5 = N3.frac (20119724147882608155408842161467883662226414642548694459003348732661492658026851896186080587460678519259601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0a112d4821b7eb84
  have hBridge2 : q11EdgeS005G021082P04AtanP4 = N3.frac (11038183704950294805023204456127045276492483549423440888185009722792389372950920866881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d96ae263afbd5d47
  have hBridge3 : q11EdgeS005G021082P04AtanDown = N3.frac (-42693543511) (1099511627776) := by simp only [q11EdgeS005G021082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42693543511 : Int) * (-42693543511 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1822738657525650207121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082P04AtanDown * q11EdgeS005G021082P04AtanDown) = N3.frac (1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P04AtanDown ^ 2) = (q11EdgeS005G021082P04AtanDown * q11EdgeS005G021082P04AtanDown) := pow_two q11EdgeS005G021082P04AtanDown
  have hBridge10 : (q11EdgeS005G021082P04AtanDown ^ 2) = N3.frac (1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11038183704950294805023204456127045276492483549423440888185009722792389372950920866881 : Int) * (1822738657525650207121 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (20119724147882608155408842161467883662226414642548694459003348732661492658026851896186080587460678519259601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P04AtanP4 * (q11EdgeS005G021082P04AtanDown ^ 2)) = N3.frac (20119724147882608155408842161467883662226414642548694459003348732661492658026851896186080587460678519259601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20119724147882608155408842161467883662226414642548694459003348732661492658026851896186080587460678519259601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (20119724147882608155408842161467883662226414642548694459003348732661492658026851896186080587460678519259601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P04AtanP4 * (q11EdgeS005G021082P04AtanDown ^ 2)) = q11EdgeS005G021082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P04AtanDown ^ 2) 4 q11EdgeS005G021082P04AtanP4 q11EdgeS005G021082P04AtanP5 q11EdgeS005G021082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a37ef7d2884019b0 : q11EdgeS005G021082P04AtanP6 = N3.frac (36672998983097951748399038457803289053729207027923189256160053849177316467663330768464955474491653055259896780187861853217818721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G021082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P04AtanP6_exact : (q11EdgeS005G021082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G021082P04AtanP6 := by
  have hBridge1 : q11EdgeS005G021082P04AtanP6 = N3.frac (36672998983097951748399038457803289053729207027923189256160053849177316467663330768464955474491653055259896780187861853217818721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a37ef7d2884019b0
  have hBridge2 : q11EdgeS005G021082P04AtanP5 = N3.frac (20119724147882608155408842161467883662226414642548694459003348732661492658026851896186080587460678519259601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0a112d4821b7eb84
  have hBridge3 : q11EdgeS005G021082P04AtanDown = N3.frac (-42693543511) (1099511627776) := by simp only [q11EdgeS005G021082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42693543511 : Int) * (-42693543511 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1822738657525650207121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082P04AtanDown * q11EdgeS005G021082P04AtanDown) = N3.frac (1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P04AtanDown ^ 2) = (q11EdgeS005G021082P04AtanDown * q11EdgeS005G021082P04AtanDown) := pow_two q11EdgeS005G021082P04AtanDown
  have hBridge10 : (q11EdgeS005G021082P04AtanDown ^ 2) = N3.frac (1822738657525650207121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20119724147882608155408842161467883662226414642548694459003348732661492658026851896186080587460678519259601 : Int) * (1822738657525650207121 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (36672998983097951748399038457803289053729207027923189256160053849177316467663330768464955474491653055259896780187861853217818721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P04AtanP5 * (q11EdgeS005G021082P04AtanDown ^ 2)) = N3.frac (36672998983097951748399038457803289053729207027923189256160053849177316467663330768464955474491653055259896780187861853217818721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36672998983097951748399038457803289053729207027923189256160053849177316467663330768464955474491653055259896780187861853217818721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (36672998983097951748399038457803289053729207027923189256160053849177316467663330768464955474491653055259896780187861853217818721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P04AtanP5 * (q11EdgeS005G021082P04AtanDown ^ 2)) = q11EdgeS005G021082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P04AtanDown ^ 2) 5 q11EdgeS005G021082P04AtanP5 q11EdgeS005G021082P04AtanP6 q11EdgeS005G021082P04AtanP5_exact hBridge19
def q11EdgeS005G021082P04AtanSeries : QI := ⟨((-6000515857326547295053914834352950794927242351918991643688520982314964384431595313174387335747413872995746890363404850426586120714917904806326222568906030898479 : Rat) / (45045 * 2 ^ 520)), ((-6000515857185928120754628039387571232852606765864251723600692791611425548942134545534864283675934114511131446946323256889314739540239821045877252003403774763729 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G021082P04AtanShifted : QI := ⟨((6264224641992305963913921295592655055161016838345087601802115482274332233985522033091873768773014750704213768359647092790902043599650059361834490530168766298767791833528819713 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1252844928401143290684202929777895162402830111878346183210302915318754547069713117305993571053865063081031081326269765919778376580113588673392098960148779242515298069925876531 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G021082P04AtanPositive : QI := ⟨((6264224641992305963913921295592655055161016838345087601802115482274332233985522033091873768773014750704213768359647092790902043599650059361834490530168766298767791833528819713 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1252844928401143290684202929777895162402830111878346183210302915318754547069713117305993571053865063081031081326269765919778376580113588673392098960148779242515298069925876531 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G021082P04AtanValue : QI := ⟨((-58389228903 : Rat) / 137438953472), ((-233556915611 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a3e7de6b04d913fb : q11EdgeS005G021082P04AtanSeries.lo = N3.frac (-6000515857326547295053914834352950794927242351918991643688520982314964384431595313174387335747413872995746890363404850426586120714917904806326222568906030898479) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_27d451fd234170f8 : q11EdgeS005G021082P04AtanSeries.hi = N3.frac (-6000515857185928120754628039387571232852606765864251723600692791611425548942134545534864283675934114511131446946323256889314739540239821045877252003403774763729) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P04AtanSeries_exact : atser q11EdgeS005G021082P04AtanRatio = q11EdgeS005G021082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G021082P04AtanRatio q11EdgeS005G021082P04AtanDown q11EdgeS005G021082P04AtanUp q11EdgeS005G021082P04AtanH0 q11EdgeS005G021082P04AtanP6 q11EdgeS005G021082P04AtanSeries
    q11EdgeS005G021082P04AtanDown_exact q11EdgeS005G021082P04AtanUp_exact q11EdgeS005G021082P04AtanH0_exact q11EdgeS005G021082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P04AtanDown = N3.frac (-42693543511) (1099511627776) := by simp only [q11EdgeS005G021082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G021082P04AtanUp = N3.frac (-21346771755) (549755813888) := by simp only [q11EdgeS005G021082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G021082P04AtanH0 = N3.frac (8943003076401362229690241139406087149037787407912433790964506635052194328553581962040775124853858757383612135461318956041173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8b7b3f81560399f4
  have hBridge7 : q11EdgeS005G021082P04AtanP6 = N3.frac (36672998983097951748399038457803289053729207027923189256160053849177316467663330768464955474491653055259896780187861853217818721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a37ef7d2884019b0
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-42693543511 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G021082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-42693543511 : Int) * (8943003076401362229690241139406087149037787407912433790964506635052194328553581962040775124853858757383612135461318956041173 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-381808490961348415652952286137315998395702718482877397732449842680249056322129781191292583149114676374605637223665446907192915782978403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G021082P04AtanDown * q11EdgeS005G021082P04AtanH0) = N3.frac (-381808490961348415652952286137315998395702718482877397732449842680249056322129781191292583149114676374605637223665446907192915782978403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G021082P04AtanDown) = N3.frac (42693543511) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-42693543511) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (42693543511 : Int) * (36672998983097951748399038457803289053729207027923189256160053849177316467663330768464955474491653055259896780187861853217818721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1565700277763751156545252872988787058694297917058165672473756983789954792166401236662643643228887040321054490598319282784412038925523869431 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G021082P04AtanDown) * q11EdgeS005G021082P04AtanP6) = N3.frac (1565700277763751156545252872988787058694297917058165672473756983789954792166401236662643643228887040321054490598319282784412038925523869431) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1565700277763751156545252872988787058694297917058165672473756983789954792166401236662643643228887040321054490598319282784412038925523869431 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1565700277763751156545252872988787058694297917058165672473756983789954792166401236662643643228887040321054490598319282784412038925523869431 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G021082P04AtanDown) * q11EdgeS005G021082P04AtanP6) / (13 : Rat)) = N3.frac (1565700277763751156545252872988787058694297917058165672473756983789954792166401236662643643228887040321054490598319282784412038925523869431) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-381808490961348415652952286137315998395702718482877397732449842680249056322129781191292583149114676374605637223665446907192915782978403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1565700277763751156545252872988787058694297917058165672473756983789954792166401236662643643228887040321054490598319282784412038925523869431 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-6000515857326547295053914834352950794927242351918991643688520982314964384431595313174387335747413872995746890363404850426586120714917904806326222568906030898479 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G021082P04AtanDown * q11EdgeS005G021082P04AtanH0) - (((-q11EdgeS005G021082P04AtanDown) * q11EdgeS005G021082P04AtanP6) / (13 : Rat))) = N3.frac (-6000515857326547295053914834352950794927242351918991643688520982314964384431595313174387335747413872995746890363404850426586120714917904806326222568906030898479) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-381808490961348415652952286137315998395702718482877397732449842680249056322129781191292583149114676374605637223665446907192915782978403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1565700277763751156545252872988787058694297917058165672473756983789954792166401236662643643228887040321054490598319282784412038925523869431 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-6000515857326547284203611909450155280068639942106697326937036417101876274188459415510000626034253302923626442787217661001678500868565275110350792815025615741649 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G021082P04AtanDown * q11EdgeS005G021082P04AtanH0) + (((-q11EdgeS005G021082P04AtanDown) * q11EdgeS005G021082P04AtanP6) / (13 : Rat))) = N3.frac (-6000515857326547284203611909450155280068639942106697326937036417101876274188459415510000626034253302923626442787217661001678500868565275110350792815025615741649) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-21346771755 : Int) * 1099511627776 - (-42693543511 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G021082P04AtanUp - q11EdgeS005G021082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-6000515857326547284203611909450155280068639942106697326937036417101876274188459415510000626034253302923626442787217661001678500868565275110350792815025615741649 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-6000515857185928120754628039387571232852606765864251723600692791611425548942134545534864283675934114511131446946323256889314739540239821045877252003403774763729 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G021082P04AtanDown * q11EdgeS005G021082P04AtanH0) + (((-q11EdgeS005G021082P04AtanDown) * q11EdgeS005G021082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G021082P04AtanUp - q11EdgeS005G021082P04AtanDown)) = N3.frac (-6000515857185928120754628039387571232852606765864251723600692791611425548942134545534864283675934114511131446946323256889314739540239821045877252003403774763729) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G021082P04AtanSeries.lo = N3.frac (-6000515857326547295053914834352950794927242351918991643688520982314964384431595313174387335747413872995746890363404850426586120714917904806326222568906030898479) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3e7de6b04d913fb
  have hBridge53 : q11EdgeS005G021082P04AtanSeries.hi = N3.frac (-6000515857185928120754628039387571232852606765864251723600692791611425548942134545534864283675934114511131446946323256889314739540239821045877252003403774763729) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27d451fd234170f8
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-6000515857326547295053914834352950794927242351918991643688520982314964384431595313174387335747413872995746890363404850426586120714917904806326222568906030898479 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-6000515857326547295053914834352950794927242351918991643688520982314964384431595313174387335747413872995746890363404850426586120714917904806326222568906030898479 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G021082P04AtanDown * q11EdgeS005G021082P04AtanH0) - (((-q11EdgeS005G021082P04AtanDown) * q11EdgeS005G021082P04AtanP6) / (13 : Rat))) = q11EdgeS005G021082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-6000515857185928120754628039387571232852606765864251723600692791611425548942134545534864283675934114511131446946323256889314739540239821045877252003403774763729 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-6000515857185928120754628039387571232852606765864251723600692791611425548942134545534864283675934114511131446946323256889314739540239821045877252003403774763729 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G021082P04AtanDown * q11EdgeS005G021082P04AtanH0) + (((-q11EdgeS005G021082P04AtanDown) * q11EdgeS005G021082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G021082P04AtanUp - q11EdgeS005G021082P04AtanDown)) = q11EdgeS005G021082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_a8470de554684363 : q11EdgeS005G021082P04AtanShifted.lo = N3.frac (6264224641992305963913921295592655055161016838345087601802115482274332233985522033091873768773014750704213768359647092790902043599650059361834490530168766298767791833528819713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f36d1a78078831c2 : q11EdgeS005G021082P04AtanShifted.hi = N3.frac (1252844928401143290684202929777895162402830111878346183210302915318754547069713117305993571053865063081031081326269765919778376580113588673392098960148779242515298069925876531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P04AtanShifted_exact : atanS q11EdgeS005G021082P04AtanReduced = q11EdgeS005G021082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G021082P04AtanReduced q11EdgeS005G021082P04AtanRatio q11EdgeS005G021082P04AtanIndex q11EdgeS005G021082P04AtanSeries q11EdgeS005G021082P04AtanShifted
    q11EdgeS005G021082P04AtanIndex_exact q11EdgeS005G021082P04AtanRatio_exact q11EdgeS005G021082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G021082P04AtanSeries.lo = N3.frac (-6000515857326547295053914834352950794927242351918991643688520982314964384431595313174387335747413872995746890363404850426586120714917904806326222568906030898479) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3e7de6b04d913fb
  have hBridge9 : q11EdgeS005G021082P04AtanSeries.hi = N3.frac (-6000515857185928120754628039387571232852606765864251723600692791611425548942134545534864283675934114511131446946323256889314739540239821045877252003403774763729) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27d451fd234170f8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-6000515857326547295053914834352950794927242351918991643688520982314964384431595313174387335747413872995746890363404850426586120714917904806326222568906030898479 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6264224641992305963913921295592655055161016838345087601802115482274332233985522033091873768773014750704213768359647092790902043599650059361834490530168766298767791833528819713 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G021082P04AtanSeries.lo) = N3.frac (6264224641992305963913921295592655055161016838345087601802115482274332233985522033091873768773014750704213768359647092790902043599650059361834490530168766298767791833528819713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-6000515857185928120754628039387571232852606765864251723600692791611425548942134545534864283675934114511131446946323256889314739540239821045877252003403774763729 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1252844928401143290684202929777895162402830111878346183210302915318754547069713117305993571053865063081031081326269765919778376580113588673392098960148779242515298069925876531 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G021082P04AtanSeries.hi) = N3.frac (1252844928401143290684202929777895162402830111878346183210302915318754547069713117305993571053865063081031081326269765919778376580113588673392098960148779242515298069925876531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G021082P04AtanShifted.lo = N3.frac (6264224641992305963913921295592655055161016838345087601802115482274332233985522033091873768773014750704213768359647092790902043599650059361834490530168766298767791833528819713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8470de554684363
  have hBridge21 : q11EdgeS005G021082P04AtanShifted.hi = N3.frac (1252844928401143290684202929777895162402830111878346183210302915318754547069713117305993571053865063081031081326269765919778376580113588673392098960148779242515298069925876531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f36d1a78078831c2
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6264224641992305963913921295592655055161016838345087601802115482274332233985522033091873768773014750704213768359647092790902043599650059361834490530168766298767791833528819713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6264224641992305963913921295592655055161016838345087601802115482274332233985522033091873768773014750704213768359647092790902043599650059361834490530168766298767791833528819713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G021082P04AtanSeries.lo) = q11EdgeS005G021082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1252844928401143290684202929777895162402830111878346183210302915318754547069713117305993571053865063081031081326269765919778376580113588673392098960148779242515298069925876531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1252844928401143290684202929777895162402830111878346183210302915318754547069713117305993571053865063081031081326269765919778376580113588673392098960148779242515298069925876531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G021082P04AtanSeries.hi) = q11EdgeS005G021082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G021082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7ad4777ed4b73f4c : q11EdgeS005G021082P04AtanPositive.lo = N3.frac (6264224641992305963913921295592655055161016838345087601802115482274332233985522033091873768773014750704213768359647092790902043599650059361834490530168766298767791833528819713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_025fd6747b625eb7 : q11EdgeS005G021082P04AtanPositive.hi = N3.frac (1252844928401143290684202929777895162402830111878346183210302915318754547069713117305993571053865063081031081326269765919778376580113588673392098960148779242515298069925876531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P04AtanPositive_exact : atanP q11EdgeS005G021082P04AtanMagnitude = q11EdgeS005G021082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G021082P04AtanMagnitude q11EdgeS005G021082P04AtanReduced q11EdgeS005G021082P04AtanShifted q11EdgeS005G021082P04AtanPositive
    q11EdgeS005G021082P04AtanReduced_exact q11EdgeS005G021082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P04AtanMagnitude = N3.frac (10612891604942460094589) (23459739352850000000000) := by simp only [q11EdgeS005G021082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (10612891604942460094589 : Int) * 1 ≤ (1 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G021082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082P04AtanShifted.lo = N3.frac (6264224641992305963913921295592655055161016838345087601802115482274332233985522033091873768773014750704213768359647092790902043599650059361834490530168766298767791833528819713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8470de554684363
  have hBridge10 : q11EdgeS005G021082P04AtanShifted.hi = N3.frac (1252844928401143290684202929777895162402830111878346183210302915318754547069713117305993571053865063081031081326269765919778376580113588673392098960148779242515298069925876531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f36d1a78078831c2
  have hBridge11 : q11EdgeS005G021082P04AtanPositive.lo = N3.frac (6264224641992305963913921295592655055161016838345087601802115482274332233985522033091873768773014750704213768359647092790902043599650059361834490530168766298767791833528819713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ad4777ed4b73f4c
  have hBridge12 : q11EdgeS005G021082P04AtanPositive.hi = N3.frac (1252844928401143290684202929777895162402830111878346183210302915318754547069713117305993571053865063081031081326269765919778376580113588673392098960148779242515298069925876531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_025fd6747b625eb7
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (6264224641992305963913921295592655055161016838345087601802115482274332233985522033091873768773014750704213768359647092790902043599650059361834490530168766298767791833528819713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6264224641992305963913921295592655055161016838345087601802115482274332233985522033091873768773014750704213768359647092790902043599650059361834490530168766298767791833528819713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G021082P04AtanShifted.lo = q11EdgeS005G021082P04AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (1252844928401143290684202929777895162402830111878346183210302915318754547069713117305993571053865063081031081326269765919778376580113588673392098960148779242515298069925876531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1252844928401143290684202929777895162402830111878346183210302915318754547069713117305993571053865063081031081326269765919778376580113588673392098960148779242515298069925876531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G021082P04AtanShifted.hi = q11EdgeS005G021082P04AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G021082P04AtanValue_exact : atanI q11EdgeS005G021082P04AtanArgument = q11EdgeS005G021082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G021082P04AtanArgument q11EdgeS005G021082P04AtanMagnitude q11EdgeS005G021082P04AtanPositive q11EdgeS005G021082P04AtanValue
    q11EdgeS005G021082P04AtanMagnitude_exact q11EdgeS005G021082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P04AtanArgument = N3.frac (-10612891604942460094589) (23459739352850000000000) := by simp only [q11EdgeS005G021082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-10612891604942460094589 : Int) * 1 < (0 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G021082P04AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082P04AtanPositive.lo = N3.frac (6264224641992305963913921295592655055161016838345087601802115482274332233985522033091873768773014750704213768359647092790902043599650059361834490530168766298767791833528819713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ad4777ed4b73f4c
  have hBridge10 : q11EdgeS005G021082P04AtanPositive.hi = N3.frac (1252844928401143290684202929777895162402830111878346183210302915318754547069713117305993571053865063081031081326269765919778376580113588673392098960148779242515298069925876531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_025fd6747b625eb7
  have hBridge11 : (-q11EdgeS005G021082P04AtanPositive.hi) = N3.frac (-1252844928401143290684202929777895162402830111878346183210302915318754547069713117305993571053865063081031081326269765919778376580113588673392098960148779242515298069925876531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1252844928401143290684202929777895162402830111878346183210302915318754547069713117305993571053865063081031081326269765919778376580113588673392098960148779242515298069925876531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt13 : (-467113831224 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (-1252844928401143290684202929777895162402830111878346183210302915318754547069713117305993571053865063081031081326269765919778376580113588673392098960148779242515298069925876531 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 227747689152745493666899186425689637256821993758204829080438543346720647730760680545207938299845056607137035365544631933579595697323797337953763046854556153968423736593874944 rfl
  have hInt14 : (-1252844928401143290684202929777895162402830111878346183210302915318754547069713117305993571053865063081031081326269765919778376580113588673392098960148779242515298069925876531 : Int) * 1099511627776 < ((-467113831224 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2721249909500888717027983411446294438975150825521992239765058650171086289450210625949130087876561998570096778364974236038624230724864353263789907458414282246031576263406125055 rfl
  have hBridge15 : (rdn (-q11EdgeS005G021082P04AtanPositive.hi)) = N3.frac (-467113831224) 1099511627776 := root129_rdn_cert (-467113831224 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G021082P04AtanPositive.lo) = N3.frac (-6264224641992305963913921295592655055161016838345087601802115482274332233985522033091873768773014750704213768359647092790902043599650059361834490530168766298767791833528819713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (6264224641992305963913921295592655055161016838345087601802115482274332233985522033091873768773014750704213768359647092790902043599650059361834490530168766298767791833528819713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-467113831222 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-6264224641992305963913921295592655055161016838345087601802115482274332233985522033091873768773014750704213768359647092790902043599650059361834490530168766298767791833528819713 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1138739599712737196637729396061892799714946743614332626202887324406132723051017160852519173375297343244472103494371392027759379761325517207839093942401274075607823151332851711 rfl
  have hInt19 : (-6264224641992305963913921295592655055161016838345087601802115482274332233985522033091873768773014750704213768359647092790902043599650059361834490530168766298767791833528819713 : Int) * 1099511627776 ≤ (-467113831222 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13606248393555433856836683593298027581444917352786652718024598643182901962853839371619170957506737932641696965158222947833259752349615235800879258583942917924392176848667148288 rfl
  have hBridge20 : (rup (-q11EdgeS005G021082P04AtanPositive.lo)) = N3.frac (-467113831222) 1099511627776 := root129_rup_cert (-467113831222 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G021082P04AtanValue.lo = N3.frac (-58389228903) (137438953472) := by simp only [q11EdgeS005G021082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G021082P04AtanValue.hi = N3.frac (-233556915611) (549755813888) := by simp only [q11EdgeS005G021082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-467113831224 : Int) * 137438953472 = (-58389228903 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G021082P04AtanPositive.hi)) = q11EdgeS005G021082P04AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-467113831222 : Int) * 549755813888 = (-233556915611 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G021082P04AtanPositive.lo)) = q11EdgeS005G021082P04AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G021082P04 : EV := ⟨⟨((31525809513 : Rat) / 1099511627776), ((31525809517 : Rat) / 1099511627776)⟩, ⟨((-10243774059 : Rat) / 1099511627776), ((-5121887029 : Rat) / 549755813888)⟩, ⟨((-58389228903 : Rat) / 137438953472), ((-233556915611 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G021082P04AtU_exact : edge q11EdgeS005G021082P04U q11EdgeS005G021082Y = q11EdgeS005G021082P04 := by
  refine q11Edge082_exact q11EdgeS005G021082P04U q11EdgeS005G021082Y q11EdgeS005G021082P04LogArgument q11EdgeS005G021082P04AtanArgument q11EdgeS005G021082P04LogValue q11EdgeS005G021082P04AtanValue q11EdgeS005G021082P04
    q11EdgeS005G021082P04LogArgument_exact q11EdgeS005G021082P04AtanArgument_exact q11EdgeS005G021082P04LogValue_exact q11EdgeS005G021082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P04U = N3.frac (-10612891604942460094589) (25989659636683470445000) := by simp only [q11EdgeS005G021082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (25989659636683470445000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-10612891604942460094589 : Int) * 1 < (0 : Int) * 25989659636683470445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G021082P04U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (5197931927336694089 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 5197931927336694089 ≤ (4691947870570000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G021082P04LogValue.lo = N3.frac (-10243774059) (549755813888) := by simp only [q11EdgeS005G021082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G021082P04LogValue.hi = N3.frac (-5121887029) (274877906944) := by simp only [q11EdgeS005G021082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-10243774059 : Int) * (1099511627776 : Int) = (-10243774059 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P04LogValue.lo) = N3.frac (-10243774059) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-5121887029 : Int) * (549755813888 : Int) = (-5121887029 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P04LogValue.hi) = N3.frac (-5121887029) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G021082P04AtanValue.lo = N3.frac (-58389228903) (137438953472) := by simp only [q11EdgeS005G021082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G021082P04AtanValue.hi = N3.frac (-233556915611) (549755813888) := by simp only [q11EdgeS005G021082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-5121887029 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-554877700917 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P04LogValue.hi) - (1 : Rat)) = N3.frac (-554877700917) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (14287966486237023675527368540160000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-10612891604942460094589 : Int) * (-554877700917 : Int) * (14287966486237023675527368540160000 : Int) = (5888856893831802491359562672038113 : Int) * 25989659636683470445000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P04LogValue.hi) - (1 : Rat))) = N3.frac (5888856893831802491359562672038113) (14287966486237023675527368540160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (5581236908686337373252878336 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (4691947870570000000 : Int) * (-58389228903 : Int) * (5581236908686337373252878336 : Int) = (-2140306392309805836599296875 : Int) * 5197931927336694089 * 137438953472 := by decide +kernel
  have hBridge52 : (q11EdgeS005G021082Y * q11EdgeS005G021082P04AtanValue.lo) = N3.frac (-2140306392309805836599296875) (5581236908686337373252878336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (14287966486237023675527368540160000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (5581236908686337373252878336 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (14287966486237023675527368540160000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((5888856893831802491359562672038113 : Int) * 5581236908686337373252878336 + (-2140306392309805836599296875 : Int) * 14287966486237023675527368540160000) * (14287966486237023675527368540160000 : Int) = (409672529518699549665362672038113 : Int) * 14287966486237023675527368540160000 * 5581236908686337373252878336 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P04AtanValue.lo)) = N3.frac (409672529518699549665362672038113) (14287966486237023675527368540160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-10243774059 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1109755401835 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1109755401835) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (5715186594494809470210947416064000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-10612891604942460094589 : Int) * (-1109755401835 : Int) * (5715186594494809470210947416064000 : Int) = (2355542757534843574864813560834163 : Int) * 25989659636683470445000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P04LogValue.lo) - (1 : Rat))) = N3.frac (2355542757534843574864813560834163) (5715186594494809470210947416064000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (22324947634745349493011513344 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (4691947870570000000 : Int) * (-233556915611 : Int) * (22324947634745349493011513344 : Int) = (-8561225569202567503658359375 : Int) * 5197931927336694089 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G021082Y * q11EdgeS005G021082P04AtanValue.hi) = N3.frac (-8561225569202567503658359375) (22324947634745349493011513344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5715186594494809470210947416064000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (22324947634745349493011513344 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (5715186594494809470210947416064000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((2355542757534843574864813560834163 : Int) * 22324947634745349493011513344 + (-8561225569202567503658359375 : Int) * 5715186594494809470210947416064000) * (5715186594494809470210947416064000 : Int) = (163869011818986293928273560834163 : Int) * 5715186594494809470210947416064000 * 22324947634745349493011513344 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P04AtanValue.hi)) = N3.frac (163869011818986293928273560834163) (5715186594494809470210947416064000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (14287966486237023675527368540160000 : Nat) := by decide +kernel
  have hInt79 : (31525809513 : Int) * 14287966486237023675527368540160000 ≤ (409672529518699549665362672038113 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (409672529518699549665362672038113 : Int) * 1099511627776 < ((31525809513 : Int)+1) * 14287966486237023675527368540160000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P04AtanValue.lo))) = N3.frac (31525809513) 1099511627776 := root129_rdn_cert (31525809513 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5715186594494809470210947416064000 : Nat) := by decide +kernel
  have hInt83 : ((31525809517 : Int)-1) * 5715186594494809470210947416064000 < (163869011818986293928273560834163 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (163869011818986293928273560834163 : Int) * 1099511627776 ≤ (31525809517 : Int) * 5715186594494809470210947416064000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P04AtanValue.hi))) = N3.frac (31525809517) 1099511627776 := root129_rup_cert (31525809517 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G021082P04.g.lo = N3.frac (31525809513) (1099511627776) := by simp only [q11EdgeS005G021082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (31525809513 : Int) * 1099511627776 = (31525809513 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P04AtanValue.lo))) = q11EdgeS005G021082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G021082P04.g.hi = N3.frac (31525809517) (1099511627776) := by simp only [q11EdgeS005G021082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (31525809517 : Int) * 1099511627776 = (31525809517 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P04AtanValue.hi))) = q11EdgeS005G021082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G021082P04.l.lo = N3.frac (-10243774059) (1099511627776) := by simp only [q11EdgeS005G021082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-10243774059 : Int) * 1099511627776 = (-10243774059 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P04LogValue.lo) = q11EdgeS005G021082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G021082P04.l.hi = N3.frac (-5121887029) (549755813888) := by simp only [q11EdgeS005G021082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-5121887029 : Int) * 549755813888 = (-5121887029 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P04LogValue.hi) = q11EdgeS005G021082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G021082P04.a.lo = N3.frac (-58389228903) (137438953472) := by simp only [q11EdgeS005G021082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-58389228903 : Int) * 137438953472 = (-58389228903 : Int) * 137438953472 := by decide +kernel
  have hBridge110 : q11EdgeS005G021082P04AtanValue.lo = q11EdgeS005G021082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G021082P04.a.hi = N3.frac (-233556915611) (549755813888) := by simp only [q11EdgeS005G021082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-233556915611 : Int) * 549755813888 = (-233556915611 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G021082P04AtanValue.hi = q11EdgeS005G021082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G021082P04_exact : edge (q11EdgeS005G021082X - pinnedEdge 4) q11EdgeS005G021082Y = q11EdgeS005G021082P04 := by
  rw [q11EdgeS005G021082P04U_exact]
  exact q11EdgeS005G021082P04AtU_exact

end Li2Lean.P0.Q11Data
end
