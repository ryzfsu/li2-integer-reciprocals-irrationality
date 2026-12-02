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

def q11EdgeS005G021082E2U : Rat := ((-43099966150796798150839 : Rat) / 25989659636683470445000)
def q11EdgeS005G021082E2LogArgument : Rat := ((2407966452703488705962844375492880449796403921 : Rat) / 675462408030653980970098047889188498025000000)
def q11EdgeS005G021082E2AtanArgument : Rat := ((-43099966150796798150839 : Rat) / 23459739352850000000000)
theorem q11EdgeS005G021082E2U_exact : q11EdgeS005G021082X - 2 = q11EdgeS005G021082E2U := by
  have hBridge1 : q11EdgeS005G021082X = N3.frac (8879353122570142739161) (25989659636683470445000) := by simp only [q11EdgeS005G021082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((8879353122570142739161 : Int) * 1 - (2 : Int) * 25989659636683470445000) * (25989659636683470445000 : Int) = (-43099966150796798150839 : Int) * 25989659636683470445000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G021082X - (2 : Rat)) = N3.frac (-43099966150796798150839) (25989659636683470445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G021082E2U = N3.frac (-43099966150796798150839) (25989659636683470445000) := by simp only [q11EdgeS005G021082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-43099966150796798150839 : Int) * 25989659636683470445000 = (-43099966150796798150839 : Int) * 25989659636683470445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G021082X - (2 : Rat)) = q11EdgeS005G021082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G021082E2LogArgument_exact : q11EdgeS005G021082E2U ^ 2 + q11EdgeS005G021082Y ^ 2 = q11EdgeS005G021082E2LogArgument := by
  have hBridge1 : q11EdgeS005G021082E2U = N3.frac (-43099966150796798150839) (25989659636683470445000) := by simp only [q11EdgeS005G021082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-43099966150796798150839 : Int) * (-43099966150796798150839 : Int) * (675462408030653980970098047889188498025000000 : Int) = (1857607082199829769159721875492880449796403921 : Int) * 25989659636683470445000 * 25989659636683470445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082E2U * q11EdgeS005G021082E2U) = N3.frac (1857607082199829769159721875492880449796403921) (675462408030653980970098047889188498025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082E2U ^ 2) = (q11EdgeS005G021082E2U * q11EdgeS005G021082E2U) := pow_two q11EdgeS005G021082E2U
  have hBridge8 : (q11EdgeS005G021082E2U ^ 2) = N3.frac (1857607082199829769159721875492880449796403921) (675462408030653980970098047889188498025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1857607082199829769159721875492880449796403921 : Int) * 27018496321226159238803921915567539921 + (22014374820146357472124900000000000000 : Int) * 675462408030653980970098047889188498025000000) * (675462408030653980970098047889188498025000000 : Int) = (2407966452703488705962844375492880449796403921 : Int) * 675462408030653980970098047889188498025000000 * 27018496321226159238803921915567539921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G021082E2U ^ 2) + (q11EdgeS005G021082Y ^ 2)) = N3.frac (2407966452703488705962844375492880449796403921) (675462408030653980970098047889188498025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G021082E2LogArgument = N3.frac (2407966452703488705962844375492880449796403921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2407966452703488705962844375492880449796403921 : Int) * 675462408030653980970098047889188498025000000 = (2407966452703488705962844375492880449796403921 : Int) * 675462408030653980970098047889188498025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G021082E2U ^ 2) + (q11EdgeS005G021082Y ^ 2)) = q11EdgeS005G021082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G021082E2AtanArgument_exact : q11EdgeS005G021082E2U / q11EdgeS005G021082Y = q11EdgeS005G021082E2AtanArgument := by
  have hBridge1 : q11EdgeS005G021082E2U = N3.frac (-43099966150796798150839) (25989659636683470445000) := by simp only [q11EdgeS005G021082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082Y = N3.frac (4691947870570000000) (5197931927336694089) := by simp only [q11EdgeS005G021082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4691947870570000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-43099966150796798150839 : Int) * 5197931927336694089 * (23459739352850000000000 : Int) = (-43099966150796798150839 : Int) * 25989659636683470445000 * (4691947870570000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082E2U / q11EdgeS005G021082Y) = N3.frac (-43099966150796798150839) (23459739352850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G021082E2AtanArgument = N3.frac (-43099966150796798150839) (23459739352850000000000) := by simp only [q11EdgeS005G021082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-43099966150796798150839 : Int) * 23459739352850000000000 = (-43099966150796798150839 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G021082E2U / q11EdgeS005G021082Y) = q11EdgeS005G021082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G021082E2LogK : Int := 2
def q11EdgeS005G021082E2LogDown : Rat := ((979916529241 : Rat) / 1099511627776)
def q11EdgeS005G021082E2LogUp : Rat := ((489958264621 : Rat) / 549755813888)
def q11EdgeS005G021082E2LogY : Rat := ((-119595098535 : Rat) / 2079428157017)
theorem q11EdgeS005G021082E2LogK_exact : logRed q11EdgeS005G021082E2LogArgument = q11EdgeS005G021082E2LogK := by
  have hBridge1 : q11EdgeS005G021082E2LogArgument = N3.frac (2407966452703488705962844375492880449796403921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (675462408030653980970098047889188498025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (122507212419236864401098094796293969543434481 : Int) * 2407966452703488705962844375492880449796403921 + (-436727868512787941094331099322918857768786699 : Int) * 675462408030653980970098047889188498025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G021082E2LogArgument.num = (2407966452703488705962844375492880449796403921 : Int) ∧ q11EdgeS005G021082E2LogArgument.den = (675462408030653980970098047889188498025000000 : Nat) := N3.canonical hInt2 (122507212419236864401098094796293969543434481) (-436727868512787941094331099322918857768786699) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 150 ≤ 2407966452703488705962844375492880449796403921 := by decide +kernel
  have hInt6 : (2407966452703488705962844375492880449796403921 : Nat) < 2 ^ (150 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 2407966452703488705962844375492880449796403921 = 150 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 148 ≤ 675462408030653980970098047889188498025000000 := by decide +kernel
  have hInt9 : (675462408030653980970098047889188498025000000 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 675462408030653980970098047889188498025000000 = 148 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2701849632122615923880392191556753992100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2407966452703488705962844375492880449796403921 : Int) * 1 * (2701849632122615923880392191556753992100000000 : Int) = (2407966452703488705962844375492880449796403921 : Int) * 675462408030653980970098047889188498025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082E2LogArgument / pow2z (2 : Int)) = N3.frac (2407966452703488705962844375492880449796403921) (2701849632122615923880392191556753992100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2701849632122615923880392191556753992100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (2407966452703488705962844375492880449796403921 : Int) * 3 ≤ (4 : Int) * 2701849632122615923880392191556753992100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G021082E2LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (2701849632122615923880392191556753992100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 2701849632122615923880392191556753992100000000 ≤ (2407966452703488705962844375492880449796403921 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G021082E2LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (150 : Int) - 148 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G021082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G021082E2LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2407966452703488705962844375492880449796403921 : Int) - (Nat.log2 675462408030653980970098047889188498025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G021082E2LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G021082E2LogDown_exact : rdn (q11EdgeS005G021082E2LogArgument / pow2z q11EdgeS005G021082E2LogK) = q11EdgeS005G021082E2LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G021082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G021082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G021082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082E2LogArgument = N3.frac (2407966452703488705962844375492880449796403921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2701849632122615923880392191556753992100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2407966452703488705962844375492880449796403921 : Int) * 1 * (2701849632122615923880392191556753992100000000 : Int) = (2407966452703488705962844375492880449796403921 : Int) * 675462408030653980970098047889188498025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082E2LogArgument / pow2z q11EdgeS005G021082E2LogK) = N3.frac (2407966452703488705962844375492880449796403921) (2701849632122615923880392191556753992100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2701849632122615923880392191556753992100000000 : Nat) := by decide +kernel
  have hInt17 : (979916529241 : Int) * 2701849632122615923880392191556753992100000000 ≤ (2407966452703488705962844375492880449796403921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2407966452703488705962844375492880449796403921 : Int) * 1099511627776 < ((979916529241 : Int)+1) * 2701849632122615923880392191556753992100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G021082E2LogArgument / pow2z q11EdgeS005G021082E2LogK)) = N3.frac (979916529241) 1099511627776 := root129_rdn_cert (979916529241 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G021082E2LogDown = N3.frac (979916529241) (1099511627776) := by simp only [q11EdgeS005G021082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (979916529241 : Int) * 1099511627776 = (979916529241 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G021082E2LogArgument / pow2z q11EdgeS005G021082E2LogK)) = q11EdgeS005G021082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G021082E2LogUp_exact : rup (q11EdgeS005G021082E2LogArgument / pow2z q11EdgeS005G021082E2LogK) = q11EdgeS005G021082E2LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G021082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G021082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G021082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082E2LogArgument = N3.frac (2407966452703488705962844375492880449796403921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2701849632122615923880392191556753992100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2407966452703488705962844375492880449796403921 : Int) * 1 * (2701849632122615923880392191556753992100000000 : Int) = (2407966452703488705962844375492880449796403921 : Int) * 675462408030653980970098047889188498025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082E2LogArgument / pow2z q11EdgeS005G021082E2LogK) = N3.frac (2407966452703488705962844375492880449796403921) (2701849632122615923880392191556753992100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2701849632122615923880392191556753992100000000 : Nat) := by decide +kernel
  have hInt17 : ((979916529242 : Int)-1) * 2701849632122615923880392191556753992100000000 < (2407966452703488705962844375492880449796403921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2407966452703488705962844375492880449796403921 : Int) * 1099511627776 ≤ (979916529242 : Int) * 2701849632122615923880392191556753992100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G021082E2LogArgument / pow2z q11EdgeS005G021082E2LogK)) = N3.frac (979916529242) 1099511627776 := root129_rup_cert (979916529242 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G021082E2LogUp = N3.frac (489958264621) (549755813888) := by simp only [q11EdgeS005G021082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (979916529242 : Int) * 549755813888 = (489958264621 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G021082E2LogArgument / pow2z q11EdgeS005G021082E2LogK)) = q11EdgeS005G021082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G021082E2LogY_exact : logCoordinate q11EdgeS005G021082E2LogDown = q11EdgeS005G021082E2LogY := by
  have hBridge1 : q11EdgeS005G021082E2LogDown = N3.frac (979916529241) (1099511627776) := by simp only [q11EdgeS005G021082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((979916529241 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-119595098535 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G021082E2LogDown - (1 : Rat)) = N3.frac (-119595098535) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((979916529241 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2079428157017 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G021082E2LogDown + (1 : Rat)) = N3.frac (2079428157017) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2079428157017 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2079428157017 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-119595098535 : Int) * 1099511627776 * (2079428157017 : Int) = (-119595098535 : Int) * 1099511627776 * (2079428157017 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G021082E2LogDown - (1 : Rat)) / (q11EdgeS005G021082E2LogDown + (1 : Rat))) = N3.frac (-119595098535) (2079428157017) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G021082E2LogDown = ((q11EdgeS005G021082E2LogDown - (1 : Rat)) / (q11EdgeS005G021082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G021082E2LogDown = N3.frac (-119595098535) (2079428157017) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G021082E2LogY = N3.frac (-119595098535) (2079428157017) := by simp only [q11EdgeS005G021082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2079428157017 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2079428157017 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-119595098535 : Int) * 2079428157017 = (-119595098535 : Int) * 2079428157017 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G021082E2LogDown = q11EdgeS005G021082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G021082E2LogH0 : Rat := ((10592946625519363517292964619035763565753565320354650216493430808496465231882014571681804675287063670566807002931655858299668 : Rat) / 10581256530843085041418162533640569734206478404504295593436160516334855706918080582385567380262070836962833800204985614333143)
def q11EdgeS005G021082E2LogH1 : Rat := ((2451955145688364280408108424582377990643452473166352750574397120369427355816231646940585994117500967 : Rat) / 7341260880582412468007196205125502998727452613526312930677110549148841353633190593262579147949954261)
def q11EdgeS005G021082E2LogH2 : Rat := ((567269071393907418425524823611695965953693814090401970132568200651679224608 : Rat) / 2829642478328166186152812497877581915756083579199186298739325916583415104915)
def q11EdgeS005G021082E2LogH3 : Rat := ((18745394547840831054006471814979417083677672933221 : Rat) / 130880131117595395024174630249011969115808552132647)
def q11EdgeS005G021082E2LogH4 : Rat := ((4335723904589877863821564 : Rat) / 38916193141756054857044601)
def q11EdgeS005G021082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G021082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G021082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G021082E2LogP1 : Rat := ((14302987593596359146225 : Rat) / 4324021460195117206338289)
def q11EdgeS005G021082E2LogP2 : Rat := ((204575454102571368588212139804136210931750625 : Rat) / 18697161588227913574882090035573138445115507447521)
def q11EdgeS005G021082E2LogP3 : Rat := ((2926040181983419677461429296618937650331635168619860939469610140625 : Rat) / 80846927952233319604366071367930911878745245119976751392552169045240431569)
def q11EdgeS005G021082E2LogP4 : Rat := ((41851116421273284603190560751544144912233822088490615487885482023346683373421727187890625 : Rat) / 349583851456305355619390295482166809463212029215538710984624311864230540649199552060122816569045441)
def q11EdgeS005G021082E2LogP5 : Rat := ((598595998951628646999346132077408820992244291856908061118420501036032296517765963538789573298650948283681640625 : Rat) / 1511608075834726434488308933377224247743782629214899370490880073762122243845440083197938197180295833851833400029283659190449)
def q11EdgeS005G021082E2LogP6 : Rat := ((8561711146581563744043518661213499649699767665751645592756869541272114951659288628885858591688725626541498686684002777927832275390625 : Rat) / 6536225759313605260792000271070582572018492350318914313771797793829617979148564373014557728983530001023365798211922219095924717860742970549371801761)
theorem q11EdgeS005G021082E2LogH6_exact : hsum (q11EdgeS005G021082E2LogY ^ 2) 6 0 = q11EdgeS005G021082E2LogH6 := by
  have hBridge1 : q11EdgeS005G021082E2LogY = N3.frac (-119595098535) (2079428157017) := by simp only [q11EdgeS005G021082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2079428157017 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2079428157017 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4324021460195117206338289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-119595098535 : Int) * (-119595098535 : Int) * (4324021460195117206338289 : Int) = (14302987593596359146225 : Int) * 2079428157017 * 2079428157017 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082E2LogY * q11EdgeS005G021082E2LogY) = N3.frac (14302987593596359146225) (4324021460195117206338289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082E2LogY ^ 2) = (q11EdgeS005G021082E2LogY * q11EdgeS005G021082E2LogY) := pow_two q11EdgeS005G021082E2LogY
  have hBridge8 : (q11EdgeS005G021082E2LogY ^ 2) = N3.frac (14302987593596359146225) (4324021460195117206338289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G021082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G021082E2LogH5_exact : hsum (q11EdgeS005G021082E2LogY ^ 2) 5 1 = q11EdgeS005G021082E2LogH5 := by
  have hBridge1 : q11EdgeS005G021082E2LogY = N3.frac (-119595098535) (2079428157017) := by simp only [q11EdgeS005G021082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2079428157017 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2079428157017 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4324021460195117206338289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-119595098535 : Int) * (-119595098535 : Int) * (4324021460195117206338289 : Int) = (14302987593596359146225 : Int) * 2079428157017 * 2079428157017 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082E2LogY * q11EdgeS005G021082E2LogY) = N3.frac (14302987593596359146225) (4324021460195117206338289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082E2LogY ^ 2) = (q11EdgeS005G021082E2LogY * q11EdgeS005G021082E2LogY) := pow_two q11EdgeS005G021082E2LogY
  have hBridge8 : (q11EdgeS005G021082E2LogY ^ 2) = N3.frac (14302987593596359146225) (4324021460195117206338289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4324021460195117206338289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14302987593596359146225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4324021460195117206338289 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082E2LogY ^ 2) * q11EdgeS005G021082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G021082E2LogY ^ 2) * q11EdgeS005G021082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G021082E2LogY ^ 2) * q11EdgeS005G021082E2LogH6)) = q11EdgeS005G021082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082E2LogY ^ 2) 5 0 q11EdgeS005G021082E2LogH6 q11EdgeS005G021082E2LogH5 q11EdgeS005G021082E2LogH6_exact hBridge32
theorem q11EdgeS005G021082E2LogH4_exact : hsum (q11EdgeS005G021082E2LogY ^ 2) 4 2 = q11EdgeS005G021082E2LogH4 := by
  have hBridge1 : q11EdgeS005G021082E2LogY = N3.frac (-119595098535) (2079428157017) := by simp only [q11EdgeS005G021082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2079428157017 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2079428157017 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4324021460195117206338289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-119595098535 : Int) * (-119595098535 : Int) * (4324021460195117206338289 : Int) = (14302987593596359146225 : Int) * 2079428157017 * 2079428157017 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082E2LogY * q11EdgeS005G021082E2LogY) = N3.frac (14302987593596359146225) (4324021460195117206338289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082E2LogY ^ 2) = (q11EdgeS005G021082E2LogY * q11EdgeS005G021082E2LogY) := pow_two q11EdgeS005G021082E2LogY
  have hBridge8 : (q11EdgeS005G021082E2LogY ^ 2) = N3.frac (14302987593596359146225) (4324021460195117206338289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082E2LogH4 = N3.frac (4335723904589877863821564) (38916193141756054857044601) := by simp only [q11EdgeS005G021082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4324021460195117206338289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4324021460195117206338289 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14302987593596359146225 : Int) * (1 : Int) * (4324021460195117206338289 : Int) = (1300271599417850831475 : Int) * 4324021460195117206338289 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082E2LogY ^ 2) * q11EdgeS005G021082E2LogH5) = N3.frac (1300271599417850831475) (4324021460195117206338289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4324021460195117206338289 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (38916193141756054857044601 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4324021460195117206338289 + (1300271599417850831475 : Int) * 9) * (38916193141756054857044601 : Int) = (4335723904589877863821564 : Int) * 9 * 4324021460195117206338289 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G021082E2LogY ^ 2) * q11EdgeS005G021082E2LogH5)) = N3.frac (4335723904589877863821564) (38916193141756054857044601) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38916193141756054857044601 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (38916193141756054857044601 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4335723904589877863821564 : Int) * 38916193141756054857044601 = (4335723904589877863821564 : Int) * 38916193141756054857044601 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G021082E2LogY ^ 2) * q11EdgeS005G021082E2LogH5)) = q11EdgeS005G021082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082E2LogY ^ 2) 4 1 q11EdgeS005G021082E2LogH5 q11EdgeS005G021082E2LogH4 q11EdgeS005G021082E2LogH5_exact hBridge32
theorem q11EdgeS005G021082E2LogH3_exact : hsum (q11EdgeS005G021082E2LogY ^ 2) 3 3 = q11EdgeS005G021082E2LogH3 := by
  have hBridge1 : q11EdgeS005G021082E2LogY = N3.frac (-119595098535) (2079428157017) := by simp only [q11EdgeS005G021082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2079428157017 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2079428157017 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4324021460195117206338289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-119595098535 : Int) * (-119595098535 : Int) * (4324021460195117206338289 : Int) = (14302987593596359146225 : Int) * 2079428157017 * 2079428157017 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082E2LogY * q11EdgeS005G021082E2LogY) = N3.frac (14302987593596359146225) (4324021460195117206338289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082E2LogY ^ 2) = (q11EdgeS005G021082E2LogY * q11EdgeS005G021082E2LogY) := pow_two q11EdgeS005G021082E2LogY
  have hBridge8 : (q11EdgeS005G021082E2LogY ^ 2) = N3.frac (14302987593596359146225) (4324021460195117206338289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082E2LogH3 = N3.frac (18745394547840831054006471814979417083677672933221) (130880131117595395024174630249011969115808552132647) := by simp only [q11EdgeS005G021082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082E2LogH4 = N3.frac (4335723904589877863821564) (38916193141756054857044601) := by simp only [q11EdgeS005G021082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4324021460195117206338289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (38916193141756054857044601 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (18697161588227913574882090035573138445115507447521 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14302987593596359146225 : Int) * (4335723904589877863821564 : Int) * (18697161588227913574882090035573138445115507447521 : Int) = (6890422801845354160625968486611234080309355100 : Int) * 4324021460195117206338289 * 38916193141756054857044601 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082E2LogY ^ 2) * q11EdgeS005G021082E2LogH4) = N3.frac (6890422801845354160625968486611234080309355100) (18697161588227913574882090035573138445115507447521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (18697161588227913574882090035573138445115507447521 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (130880131117595395024174630249011969115808552132647 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 18697161588227913574882090035573138445115507447521 + (6890422801845354160625968486611234080309355100 : Int) * 7) * (130880131117595395024174630249011969115808552132647 : Int) = (18745394547840831054006471814979417083677672933221 : Int) * 7 * 18697161588227913574882090035573138445115507447521 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G021082E2LogY ^ 2) * q11EdgeS005G021082E2LogH4)) = N3.frac (18745394547840831054006471814979417083677672933221) (130880131117595395024174630249011969115808552132647) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130880131117595395024174630249011969115808552132647 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (130880131117595395024174630249011969115808552132647 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (18745394547840831054006471814979417083677672933221 : Int) * 130880131117595395024174630249011969115808552132647 = (18745394547840831054006471814979417083677672933221 : Int) * 130880131117595395024174630249011969115808552132647 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G021082E2LogY ^ 2) * q11EdgeS005G021082E2LogH4)) = q11EdgeS005G021082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082E2LogY ^ 2) 3 2 q11EdgeS005G021082E2LogH4 q11EdgeS005G021082E2LogH3 q11EdgeS005G021082E2LogH4_exact hBridge32
theorem q11EdgeS005G021082E2LogH2_exact : hsum (q11EdgeS005G021082E2LogY ^ 2) 2 4 = q11EdgeS005G021082E2LogH2 := by
  have hBridge1 : q11EdgeS005G021082E2LogY = N3.frac (-119595098535) (2079428157017) := by simp only [q11EdgeS005G021082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2079428157017 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2079428157017 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4324021460195117206338289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-119595098535 : Int) * (-119595098535 : Int) * (4324021460195117206338289 : Int) = (14302987593596359146225 : Int) * 2079428157017 * 2079428157017 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082E2LogY * q11EdgeS005G021082E2LogY) = N3.frac (14302987593596359146225) (4324021460195117206338289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082E2LogY ^ 2) = (q11EdgeS005G021082E2LogY * q11EdgeS005G021082E2LogY) := pow_two q11EdgeS005G021082E2LogY
  have hBridge8 : (q11EdgeS005G021082E2LogY ^ 2) = N3.frac (14302987593596359146225) (4324021460195117206338289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082E2LogH2 = N3.frac (567269071393907418425524823611695965953693814090401970132568200651679224608) (2829642478328166186152812497877581915756083579199186298739325916583415104915) := by simp only [q11EdgeS005G021082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082E2LogH3 = N3.frac (18745394547840831054006471814979417083677672933221) (130880131117595395024174630249011969115808552132647) := by simp only [q11EdgeS005G021082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4324021460195117206338289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (130880131117595395024174630249011969115808552132647 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (565928495665633237230562499575516383151216715839837259747865183316683020983 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14302987593596359146225 : Int) * (18745394547840831054006471814979417083677672933221 : Int) * (565928495665633237230562499575516383151216715839837259747865183316683020983 : Int) = (268115145654836238992464807235916560495419650112942076940603466999240725 : Int) * 4324021460195117206338289 * 130880131117595395024174630249011969115808552132647 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082E2LogY ^ 2) * q11EdgeS005G021082E2LogH3) = N3.frac (268115145654836238992464807235916560495419650112942076940603466999240725) (565928495665633237230562499575516383151216715839837259747865183316683020983) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (565928495665633237230562499575516383151216715839837259747865183316683020983 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2829642478328166186152812497877581915756083579199186298739325916583415104915 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 565928495665633237230562499575516383151216715839837259747865183316683020983 + (268115145654836238992464807235916560495419650112942076940603466999240725 : Int) * 5) * (2829642478328166186152812497877581915756083579199186298739325916583415104915 : Int) = (567269071393907418425524823611695965953693814090401970132568200651679224608 : Int) * 5 * 565928495665633237230562499575516383151216715839837259747865183316683020983 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G021082E2LogY ^ 2) * q11EdgeS005G021082E2LogH3)) = N3.frac (567269071393907418425524823611695965953693814090401970132568200651679224608) (2829642478328166186152812497877581915756083579199186298739325916583415104915) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2829642478328166186152812497877581915756083579199186298739325916583415104915 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2829642478328166186152812497877581915756083579199186298739325916583415104915 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (567269071393907418425524823611695965953693814090401970132568200651679224608 : Int) * 2829642478328166186152812497877581915756083579199186298739325916583415104915 = (567269071393907418425524823611695965953693814090401970132568200651679224608 : Int) * 2829642478328166186152812497877581915756083579199186298739325916583415104915 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G021082E2LogY ^ 2) * q11EdgeS005G021082E2LogH3)) = q11EdgeS005G021082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082E2LogY ^ 2) 2 3 q11EdgeS005G021082E2LogH3 q11EdgeS005G021082E2LogH2 q11EdgeS005G021082E2LogH3_exact hBridge32
theorem q11EdgeS005G021082E2LogH1_exact : hsum (q11EdgeS005G021082E2LogY ^ 2) 1 5 = q11EdgeS005G021082E2LogH1 := by
  have hBridge1 : q11EdgeS005G021082E2LogY = N3.frac (-119595098535) (2079428157017) := by simp only [q11EdgeS005G021082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2079428157017 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2079428157017 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4324021460195117206338289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-119595098535 : Int) * (-119595098535 : Int) * (4324021460195117206338289 : Int) = (14302987593596359146225 : Int) * 2079428157017 * 2079428157017 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082E2LogY * q11EdgeS005G021082E2LogY) = N3.frac (14302987593596359146225) (4324021460195117206338289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082E2LogY ^ 2) = (q11EdgeS005G021082E2LogY * q11EdgeS005G021082E2LogY) := pow_two q11EdgeS005G021082E2LogY
  have hBridge8 : (q11EdgeS005G021082E2LogY ^ 2) = N3.frac (14302987593596359146225) (4324021460195117206338289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082E2LogH1 = N3.frac (2451955145688364280408108424582377990643452473166352750574397120369427355816231646940585994117500967) (7341260880582412468007196205125502998727452613526312930677110549148841353633190593262579147949954261) := by simp only [q11EdgeS005G021082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082E2LogH2 = N3.frac (567269071393907418425524823611695965953693814090401970132568200651679224608) (2829642478328166186152812497877581915756083579199186298739325916583415104915) := by simp only [q11EdgeS005G021082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4324021460195117206338289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2829642478328166186152812497877581915756083579199186298739325916583415104915 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2447086960194137489335732068375167666242484204508770976892370183049613784544396864420859715983318087 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14302987593596359146225 : Int) * (567269071393907418425524823611695965953693814090401970132568200651679224608 : Int) * (2447086960194137489335732068375167666242484204508770976892370183049613784544396864420859715983318087 : Int) = (1622728498075597024125452069070108133656089552527257894008979106604523757278260839908759378060960 : Int) * 4324021460195117206338289 * 2829642478328166186152812497877581915756083579199186298739325916583415104915 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082E2LogY ^ 2) * q11EdgeS005G021082E2LogH2) = N3.frac (1622728498075597024125452069070108133656089552527257894008979106604523757278260839908759378060960) (2447086960194137489335732068375167666242484204508770976892370183049613784544396864420859715983318087) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2447086960194137489335732068375167666242484204508770976892370183049613784544396864420859715983318087 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7341260880582412468007196205125502998727452613526312930677110549148841353633190593262579147949954261 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2447086960194137489335732068375167666242484204508770976892370183049613784544396864420859715983318087 + (1622728498075597024125452069070108133656089552527257894008979106604523757278260839908759378060960 : Int) * 3) * (7341260880582412468007196205125502998727452613526312930677110549148841353633190593262579147949954261 : Int) = (2451955145688364280408108424582377990643452473166352750574397120369427355816231646940585994117500967 : Int) * 3 * 2447086960194137489335732068375167666242484204508770976892370183049613784544396864420859715983318087 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G021082E2LogY ^ 2) * q11EdgeS005G021082E2LogH2)) = N3.frac (2451955145688364280408108424582377990643452473166352750574397120369427355816231646940585994117500967) (7341260880582412468007196205125502998727452613526312930677110549148841353633190593262579147949954261) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7341260880582412468007196205125502998727452613526312930677110549148841353633190593262579147949954261 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7341260880582412468007196205125502998727452613526312930677110549148841353633190593262579147949954261 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2451955145688364280408108424582377990643452473166352750574397120369427355816231646940585994117500967 : Int) * 7341260880582412468007196205125502998727452613526312930677110549148841353633190593262579147949954261 = (2451955145688364280408108424582377990643452473166352750574397120369427355816231646940585994117500967 : Int) * 7341260880582412468007196205125502998727452613526312930677110549148841353633190593262579147949954261 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G021082E2LogY ^ 2) * q11EdgeS005G021082E2LogH2)) = q11EdgeS005G021082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082E2LogY ^ 2) 1 4 q11EdgeS005G021082E2LogH2 q11EdgeS005G021082E2LogH1 q11EdgeS005G021082E2LogH2_exact hBridge32
theorem q11EdgeS005G021082E2LogH0_exact : hsum (q11EdgeS005G021082E2LogY ^ 2) 0 6 = q11EdgeS005G021082E2LogH0 := by
  have hBridge1 : q11EdgeS005G021082E2LogY = N3.frac (-119595098535) (2079428157017) := by simp only [q11EdgeS005G021082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2079428157017 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2079428157017 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4324021460195117206338289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-119595098535 : Int) * (-119595098535 : Int) * (4324021460195117206338289 : Int) = (14302987593596359146225 : Int) * 2079428157017 * 2079428157017 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082E2LogY * q11EdgeS005G021082E2LogY) = N3.frac (14302987593596359146225) (4324021460195117206338289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082E2LogY ^ 2) = (q11EdgeS005G021082E2LogY * q11EdgeS005G021082E2LogY) := pow_two q11EdgeS005G021082E2LogY
  have hBridge8 : (q11EdgeS005G021082E2LogY ^ 2) = N3.frac (14302987593596359146225) (4324021460195117206338289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082E2LogH0 = N3.frac (10592946625519363517292964619035763565753565320354650216493430808496465231882014571681804675287063670566807002931655858299668) (10581256530843085041418162533640569734206478404504295593436160516334855706918080582385567380262070836962833800204985614333143) := by simp only [q11EdgeS005G021082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082E2LogH1 = N3.frac (2451955145688364280408108424582377990643452473166352750574397120369427355816231646940585994117500967) (7341260880582412468007196205125502998727452613526312930677110549148841353633190593262579147949954261) := by simp only [q11EdgeS005G021082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4324021460195117206338289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7341260880582412468007196205125502998727452613526312930677110549148841353633190593262579147949954261 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10581256530843085041418162533640569734206478404504295593436160516334855706918080582385567380262070836962833800204985614333143 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14302987593596359146225 : Int) * (2451955145688364280408108424582377990643452473166352750574397120369427355816231646940585994117500967 : Int) * (10581256530843085041418162533640569734206478404504295593436160516334855706918080582385567380262070836962833800204985614333143 : Int) = (11690094676278475874802085395193831547086915850354623057270292161609524963933989296237295024992833603973202726670243966525 : Int) * 4324021460195117206338289 * 7341260880582412468007196205125502998727452613526312930677110549148841353633190593262579147949954261 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082E2LogY ^ 2) * q11EdgeS005G021082E2LogH1) = N3.frac (11690094676278475874802085395193831547086915850354623057270292161609524963933989296237295024992833603973202726670243966525) (10581256530843085041418162533640569734206478404504295593436160516334855706918080582385567380262070836962833800204985614333143) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10581256530843085041418162533640569734206478404504295593436160516334855706918080582385567380262070836962833800204985614333143 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10581256530843085041418162533640569734206478404504295593436160516334855706918080582385567380262070836962833800204985614333143 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10581256530843085041418162533640569734206478404504295593436160516334855706918080582385567380262070836962833800204985614333143 + (11690094676278475874802085395193831547086915850354623057270292161609524963933989296237295024992833603973202726670243966525 : Int) * 1) * (10581256530843085041418162533640569734206478404504295593436160516334855706918080582385567380262070836962833800204985614333143 : Int) = (10592946625519363517292964619035763565753565320354650216493430808496465231882014571681804675287063670566807002931655858299668 : Int) * 1 * 10581256530843085041418162533640569734206478404504295593436160516334855706918080582385567380262070836962833800204985614333143 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G021082E2LogY ^ 2) * q11EdgeS005G021082E2LogH1)) = N3.frac (10592946625519363517292964619035763565753565320354650216493430808496465231882014571681804675287063670566807002931655858299668) (10581256530843085041418162533640569734206478404504295593436160516334855706918080582385567380262070836962833800204985614333143) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10581256530843085041418162533640569734206478404504295593436160516334855706918080582385567380262070836962833800204985614333143 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10581256530843085041418162533640569734206478404504295593436160516334855706918080582385567380262070836962833800204985614333143 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10592946625519363517292964619035763565753565320354650216493430808496465231882014571681804675287063670566807002931655858299668 : Int) * 10581256530843085041418162533640569734206478404504295593436160516334855706918080582385567380262070836962833800204985614333143 = (10592946625519363517292964619035763565753565320354650216493430808496465231882014571681804675287063670566807002931655858299668 : Int) * 10581256530843085041418162533640569734206478404504295593436160516334855706918080582385567380262070836962833800204985614333143 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G021082E2LogY ^ 2) * q11EdgeS005G021082E2LogH1)) = q11EdgeS005G021082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082E2LogY ^ 2) 0 5 q11EdgeS005G021082E2LogH1 q11EdgeS005G021082E2LogH0 q11EdgeS005G021082E2LogH1_exact hBridge32
theorem q11EdgeS005G021082E2LogP0_exact : (q11EdgeS005G021082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G021082E2LogP0 := by
  have hBridge1 : q11EdgeS005G021082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G021082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G021082E2LogP1_exact : (q11EdgeS005G021082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G021082E2LogP1 := by
  have hBridge1 : q11EdgeS005G021082E2LogP1 = N3.frac (14302987593596359146225) (4324021460195117206338289) := by simp only [q11EdgeS005G021082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082E2LogY = N3.frac (-119595098535) (2079428157017) := by simp only [q11EdgeS005G021082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2079428157017 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2079428157017 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4324021460195117206338289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-119595098535 : Int) * (-119595098535 : Int) * (4324021460195117206338289 : Int) = (14302987593596359146225 : Int) * 2079428157017 * 2079428157017 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082E2LogY * q11EdgeS005G021082E2LogY) = N3.frac (14302987593596359146225) (4324021460195117206338289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082E2LogY ^ 2) = (q11EdgeS005G021082E2LogY * q11EdgeS005G021082E2LogY) := pow_two q11EdgeS005G021082E2LogY
  have hBridge10 : (q11EdgeS005G021082E2LogY ^ 2) = N3.frac (14302987593596359146225) (4324021460195117206338289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4324021460195117206338289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4324021460195117206338289 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (14302987593596359146225 : Int) * (4324021460195117206338289 : Int) = (14302987593596359146225 : Int) * 1 * 4324021460195117206338289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082E2LogP0 * (q11EdgeS005G021082E2LogY ^ 2)) = N3.frac (14302987593596359146225) (4324021460195117206338289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4324021460195117206338289 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4324021460195117206338289 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14302987593596359146225 : Int) * 4324021460195117206338289 = (14302987593596359146225 : Int) * 4324021460195117206338289 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082E2LogP0 * (q11EdgeS005G021082E2LogY ^ 2)) = q11EdgeS005G021082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082E2LogY ^ 2) 0 q11EdgeS005G021082E2LogP0 q11EdgeS005G021082E2LogP1 q11EdgeS005G021082E2LogP0_exact hBridge19
theorem q11EdgeS005G021082E2LogP2_exact : (q11EdgeS005G021082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G021082E2LogP2 := by
  have hBridge1 : q11EdgeS005G021082E2LogP2 = N3.frac (204575454102571368588212139804136210931750625) (18697161588227913574882090035573138445115507447521) := by simp only [q11EdgeS005G021082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082E2LogP1 = N3.frac (14302987593596359146225) (4324021460195117206338289) := by simp only [q11EdgeS005G021082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082E2LogY = N3.frac (-119595098535) (2079428157017) := by simp only [q11EdgeS005G021082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2079428157017 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2079428157017 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4324021460195117206338289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-119595098535 : Int) * (-119595098535 : Int) * (4324021460195117206338289 : Int) = (14302987593596359146225 : Int) * 2079428157017 * 2079428157017 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082E2LogY * q11EdgeS005G021082E2LogY) = N3.frac (14302987593596359146225) (4324021460195117206338289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082E2LogY ^ 2) = (q11EdgeS005G021082E2LogY * q11EdgeS005G021082E2LogY) := pow_two q11EdgeS005G021082E2LogY
  have hBridge10 : (q11EdgeS005G021082E2LogY ^ 2) = N3.frac (14302987593596359146225) (4324021460195117206338289) := hBridge9.trans hBridge8
  have hInt11 : (4324021460195117206338289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4324021460195117206338289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (18697161588227913574882090035573138445115507447521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14302987593596359146225 : Int) * (14302987593596359146225 : Int) * (18697161588227913574882090035573138445115507447521 : Int) = (204575454102571368588212139804136210931750625 : Int) * 4324021460195117206338289 * 4324021460195117206338289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082E2LogP1 * (q11EdgeS005G021082E2LogY ^ 2)) = N3.frac (204575454102571368588212139804136210931750625) (18697161588227913574882090035573138445115507447521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18697161588227913574882090035573138445115507447521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (18697161588227913574882090035573138445115507447521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (204575454102571368588212139804136210931750625 : Int) * 18697161588227913574882090035573138445115507447521 = (204575454102571368588212139804136210931750625 : Int) * 18697161588227913574882090035573138445115507447521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082E2LogP1 * (q11EdgeS005G021082E2LogY ^ 2)) = q11EdgeS005G021082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082E2LogY ^ 2) 1 q11EdgeS005G021082E2LogP1 q11EdgeS005G021082E2LogP2 q11EdgeS005G021082E2LogP1_exact hBridge19
theorem q11EdgeS005G021082E2LogP3_exact : (q11EdgeS005G021082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G021082E2LogP3 := by
  have hBridge1 : q11EdgeS005G021082E2LogP3 = N3.frac (2926040181983419677461429296618937650331635168619860939469610140625) (80846927952233319604366071367930911878745245119976751392552169045240431569) := by simp only [q11EdgeS005G021082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082E2LogP2 = N3.frac (204575454102571368588212139804136210931750625) (18697161588227913574882090035573138445115507447521) := by simp only [q11EdgeS005G021082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082E2LogY = N3.frac (-119595098535) (2079428157017) := by simp only [q11EdgeS005G021082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2079428157017 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2079428157017 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4324021460195117206338289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-119595098535 : Int) * (-119595098535 : Int) * (4324021460195117206338289 : Int) = (14302987593596359146225 : Int) * 2079428157017 * 2079428157017 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082E2LogY * q11EdgeS005G021082E2LogY) = N3.frac (14302987593596359146225) (4324021460195117206338289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082E2LogY ^ 2) = (q11EdgeS005G021082E2LogY * q11EdgeS005G021082E2LogY) := pow_two q11EdgeS005G021082E2LogY
  have hBridge10 : (q11EdgeS005G021082E2LogY ^ 2) = N3.frac (14302987593596359146225) (4324021460195117206338289) := hBridge9.trans hBridge8
  have hInt11 : (18697161588227913574882090035573138445115507447521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4324021460195117206338289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (80846927952233319604366071367930911878745245119976751392552169045240431569 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (204575454102571368588212139804136210931750625 : Int) * (14302987593596359146225 : Int) * (80846927952233319604366071367930911878745245119976751392552169045240431569 : Int) = (2926040181983419677461429296618937650331635168619860939469610140625 : Int) * 18697161588227913574882090035573138445115507447521 * 4324021460195117206338289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082E2LogP2 * (q11EdgeS005G021082E2LogY ^ 2)) = N3.frac (2926040181983419677461429296618937650331635168619860939469610140625) (80846927952233319604366071367930911878745245119976751392552169045240431569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (80846927952233319604366071367930911878745245119976751392552169045240431569 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (80846927952233319604366071367930911878745245119976751392552169045240431569 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2926040181983419677461429296618937650331635168619860939469610140625 : Int) * 80846927952233319604366071367930911878745245119976751392552169045240431569 = (2926040181983419677461429296618937650331635168619860939469610140625 : Int) * 80846927952233319604366071367930911878745245119976751392552169045240431569 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082E2LogP2 * (q11EdgeS005G021082E2LogY ^ 2)) = q11EdgeS005G021082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082E2LogY ^ 2) 2 q11EdgeS005G021082E2LogP2 q11EdgeS005G021082E2LogP3 q11EdgeS005G021082E2LogP2_exact hBridge19
theorem q11EdgeS005G021082E2LogP4_exact : (q11EdgeS005G021082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G021082E2LogP4 := by
  have hBridge1 : q11EdgeS005G021082E2LogP4 = N3.frac (41851116421273284603190560751544144912233822088490615487885482023346683373421727187890625) (349583851456305355619390295482166809463212029215538710984624311864230540649199552060122816569045441) := by simp only [q11EdgeS005G021082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082E2LogP3 = N3.frac (2926040181983419677461429296618937650331635168619860939469610140625) (80846927952233319604366071367930911878745245119976751392552169045240431569) := by simp only [q11EdgeS005G021082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082E2LogY = N3.frac (-119595098535) (2079428157017) := by simp only [q11EdgeS005G021082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2079428157017 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2079428157017 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4324021460195117206338289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-119595098535 : Int) * (-119595098535 : Int) * (4324021460195117206338289 : Int) = (14302987593596359146225 : Int) * 2079428157017 * 2079428157017 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082E2LogY * q11EdgeS005G021082E2LogY) = N3.frac (14302987593596359146225) (4324021460195117206338289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082E2LogY ^ 2) = (q11EdgeS005G021082E2LogY * q11EdgeS005G021082E2LogY) := pow_two q11EdgeS005G021082E2LogY
  have hBridge10 : (q11EdgeS005G021082E2LogY ^ 2) = N3.frac (14302987593596359146225) (4324021460195117206338289) := hBridge9.trans hBridge8
  have hInt11 : (80846927952233319604366071367930911878745245119976751392552169045240431569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4324021460195117206338289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (349583851456305355619390295482166809463212029215538710984624311864230540649199552060122816569045441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2926040181983419677461429296618937650331635168619860939469610140625 : Int) * (14302987593596359146225 : Int) * (349583851456305355619390295482166809463212029215538710984624311864230540649199552060122816569045441 : Int) = (41851116421273284603190560751544144912233822088490615487885482023346683373421727187890625 : Int) * 80846927952233319604366071367930911878745245119976751392552169045240431569 * 4324021460195117206338289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082E2LogP3 * (q11EdgeS005G021082E2LogY ^ 2)) = N3.frac (41851116421273284603190560751544144912233822088490615487885482023346683373421727187890625) (349583851456305355619390295482166809463212029215538710984624311864230540649199552060122816569045441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (349583851456305355619390295482166809463212029215538710984624311864230540649199552060122816569045441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (349583851456305355619390295482166809463212029215538710984624311864230540649199552060122816569045441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (41851116421273284603190560751544144912233822088490615487885482023346683373421727187890625 : Int) * 349583851456305355619390295482166809463212029215538710984624311864230540649199552060122816569045441 = (41851116421273284603190560751544144912233822088490615487885482023346683373421727187890625 : Int) * 349583851456305355619390295482166809463212029215538710984624311864230540649199552060122816569045441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082E2LogP3 * (q11EdgeS005G021082E2LogY ^ 2)) = q11EdgeS005G021082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082E2LogY ^ 2) 3 q11EdgeS005G021082E2LogP3 q11EdgeS005G021082E2LogP4 q11EdgeS005G021082E2LogP3_exact hBridge19
theorem q11EdgeS005G021082E2LogP5_exact : (q11EdgeS005G021082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G021082E2LogP5 := by
  have hBridge1 : q11EdgeS005G021082E2LogP5 = N3.frac (598595998951628646999346132077408820992244291856908061118420501036032296517765963538789573298650948283681640625) (1511608075834726434488308933377224247743782629214899370490880073762122243845440083197938197180295833851833400029283659190449) := by simp only [q11EdgeS005G021082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082E2LogP4 = N3.frac (41851116421273284603190560751544144912233822088490615487885482023346683373421727187890625) (349583851456305355619390295482166809463212029215538710984624311864230540649199552060122816569045441) := by simp only [q11EdgeS005G021082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082E2LogY = N3.frac (-119595098535) (2079428157017) := by simp only [q11EdgeS005G021082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2079428157017 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2079428157017 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4324021460195117206338289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-119595098535 : Int) * (-119595098535 : Int) * (4324021460195117206338289 : Int) = (14302987593596359146225 : Int) * 2079428157017 * 2079428157017 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082E2LogY * q11EdgeS005G021082E2LogY) = N3.frac (14302987593596359146225) (4324021460195117206338289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082E2LogY ^ 2) = (q11EdgeS005G021082E2LogY * q11EdgeS005G021082E2LogY) := pow_two q11EdgeS005G021082E2LogY
  have hBridge10 : (q11EdgeS005G021082E2LogY ^ 2) = N3.frac (14302987593596359146225) (4324021460195117206338289) := hBridge9.trans hBridge8
  have hInt11 : (349583851456305355619390295482166809463212029215538710984624311864230540649199552060122816569045441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4324021460195117206338289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1511608075834726434488308933377224247743782629214899370490880073762122243845440083197938197180295833851833400029283659190449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (41851116421273284603190560751544144912233822088490615487885482023346683373421727187890625 : Int) * (14302987593596359146225 : Int) * (1511608075834726434488308933377224247743782629214899370490880073762122243845440083197938197180295833851833400029283659190449 : Int) = (598595998951628646999346132077408820992244291856908061118420501036032296517765963538789573298650948283681640625 : Int) * 349583851456305355619390295482166809463212029215538710984624311864230540649199552060122816569045441 * 4324021460195117206338289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082E2LogP4 * (q11EdgeS005G021082E2LogY ^ 2)) = N3.frac (598595998951628646999346132077408820992244291856908061118420501036032296517765963538789573298650948283681640625) (1511608075834726434488308933377224247743782629214899370490880073762122243845440083197938197180295833851833400029283659190449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1511608075834726434488308933377224247743782629214899370490880073762122243845440083197938197180295833851833400029283659190449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1511608075834726434488308933377224247743782629214899370490880073762122243845440083197938197180295833851833400029283659190449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (598595998951628646999346132077408820992244291856908061118420501036032296517765963538789573298650948283681640625 : Int) * 1511608075834726434488308933377224247743782629214899370490880073762122243845440083197938197180295833851833400029283659190449 = (598595998951628646999346132077408820992244291856908061118420501036032296517765963538789573298650948283681640625 : Int) * 1511608075834726434488308933377224247743782629214899370490880073762122243845440083197938197180295833851833400029283659190449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082E2LogP4 * (q11EdgeS005G021082E2LogY ^ 2)) = q11EdgeS005G021082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082E2LogY ^ 2) 4 q11EdgeS005G021082E2LogP4 q11EdgeS005G021082E2LogP5 q11EdgeS005G021082E2LogP4_exact hBridge19
theorem q11EdgeS005G021082E2LogP6_exact : (q11EdgeS005G021082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G021082E2LogP6 := by
  have hBridge1 : q11EdgeS005G021082E2LogP6 = N3.frac (8561711146581563744043518661213499649699767665751645592756869541272114951659288628885858591688725626541498686684002777927832275390625) (6536225759313605260792000271070582572018492350318914313771797793829617979148564373014557728983530001023365798211922219095924717860742970549371801761) := by simp only [q11EdgeS005G021082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082E2LogP5 = N3.frac (598595998951628646999346132077408820992244291856908061118420501036032296517765963538789573298650948283681640625) (1511608075834726434488308933377224247743782629214899370490880073762122243845440083197938197180295833851833400029283659190449) := by simp only [q11EdgeS005G021082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082E2LogY = N3.frac (-119595098535) (2079428157017) := by simp only [q11EdgeS005G021082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2079428157017 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2079428157017 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4324021460195117206338289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-119595098535 : Int) * (-119595098535 : Int) * (4324021460195117206338289 : Int) = (14302987593596359146225 : Int) * 2079428157017 * 2079428157017 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082E2LogY * q11EdgeS005G021082E2LogY) = N3.frac (14302987593596359146225) (4324021460195117206338289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082E2LogY ^ 2) = (q11EdgeS005G021082E2LogY * q11EdgeS005G021082E2LogY) := pow_two q11EdgeS005G021082E2LogY
  have hBridge10 : (q11EdgeS005G021082E2LogY ^ 2) = N3.frac (14302987593596359146225) (4324021460195117206338289) := hBridge9.trans hBridge8
  have hInt11 : (1511608075834726434488308933377224247743782629214899370490880073762122243845440083197938197180295833851833400029283659190449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4324021460195117206338289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6536225759313605260792000271070582572018492350318914313771797793829617979148564373014557728983530001023365798211922219095924717860742970549371801761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (598595998951628646999346132077408820992244291856908061118420501036032296517765963538789573298650948283681640625 : Int) * (14302987593596359146225 : Int) * (6536225759313605260792000271070582572018492350318914313771797793829617979148564373014557728983530001023365798211922219095924717860742970549371801761 : Int) = (8561711146581563744043518661213499649699767665751645592756869541272114951659288628885858591688725626541498686684002777927832275390625 : Int) * 1511608075834726434488308933377224247743782629214899370490880073762122243845440083197938197180295833851833400029283659190449 * 4324021460195117206338289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082E2LogP5 * (q11EdgeS005G021082E2LogY ^ 2)) = N3.frac (8561711146581563744043518661213499649699767665751645592756869541272114951659288628885858591688725626541498686684002777927832275390625) (6536225759313605260792000271070582572018492350318914313771797793829617979148564373014557728983530001023365798211922219095924717860742970549371801761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6536225759313605260792000271070582572018492350318914313771797793829617979148564373014557728983530001023365798211922219095924717860742970549371801761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6536225759313605260792000271070582572018492350318914313771797793829617979148564373014557728983530001023365798211922219095924717860742970549371801761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8561711146581563744043518661213499649699767665751645592756869541272114951659288628885858591688725626541498686684002777927832275390625 : Int) * 6536225759313605260792000271070582572018492350318914313771797793829617979148564373014557728983530001023365798211922219095924717860742970549371801761 = (8561711146581563744043518661213499649699767665751645592756869541272114951659288628885858591688725626541498686684002777927832275390625 : Int) * 6536225759313605260792000271070582572018492350318914313771797793829617979148564373014557728983530001023365798211922219095924717860742970549371801761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082E2LogP5 * (q11EdgeS005G021082E2LogY ^ 2)) = q11EdgeS005G021082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082E2LogY ^ 2) 5 q11EdgeS005G021082E2LogP5 q11EdgeS005G021082E2LogP6 q11EdgeS005G021082E2LogP5_exact hBridge19
def q11EdgeS005G021082E2LogPositive : QI := ⟨((698816808379 : Rat) / 549755813888), ((174704202095 : Rat) / 137438953472)⟩
theorem q11EdgeS005G021082E2LogPositive_exact : logPos q11EdgeS005G021082E2LogArgument q11EdgeS005G021082E2LogK = q11EdgeS005G021082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G021082E2LogArgument q11EdgeS005G021082E2LogK q11EdgeS005G021082E2LogDown q11EdgeS005G021082E2LogUp q11EdgeS005G021082E2LogY q11EdgeS005G021082E2LogH0 q11EdgeS005G021082E2LogP6 q11EdgeS005G021082E2LogPositive
    q11EdgeS005G021082E2LogDown_exact q11EdgeS005G021082E2LogUp_exact q11EdgeS005G021082E2LogY_exact q11EdgeS005G021082E2LogH0_exact q11EdgeS005G021082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082E2LogDown = N3.frac (979916529241) (1099511627776) := by simp only [q11EdgeS005G021082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G021082E2LogUp = N3.frac (489958264621) (549755813888) := by simp only [q11EdgeS005G021082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G021082E2LogY = N3.frac (-119595098535) (2079428157017) := by simp only [q11EdgeS005G021082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G021082E2LogH0 = N3.frac (10592946625519363517292964619035763565753565320354650216493430808496465231882014571681804675287063670566807002931655858299668) (10581256530843085041418162533640569734206478404504295593436160516334855706918080582385567380262070836962833800204985614333143) := by simp only [q11EdgeS005G021082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G021082E2LogP6 = N3.frac (8561711146581563744043518661213499649699767665751645592756869541272114951659288628885858591688725626541498686684002777927832275390625) (6536225759313605260792000271070582572018492350318914313771797793829617979148564373014557728983530001023365798211922219095924717860742970549371801761) := by simp only [q11EdgeS005G021082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (979916529241 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G021082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2079428157017 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-119595098535 : Int) * 1 < (0 : Int) * 2079428157017 := by decide +kernel
  have hBridge16 : q11EdgeS005G021082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G021082E2LogY) = N3.frac (119595098535) (2079428157017) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-119595098535) (2079428157017))
  have hInt18 : (2079428157017 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (10581256530843085041418162533640569734206478404504295593436160516334855706918080582385567380262070836962833800204985614333143 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (22002962766855131344894770829358769185902846931620178017318749584726772126275289002425114410838230782973528170885927632827765087951114431 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-119595098535 : Int) * (10592946625519363517292964619035763565753565320354650216493430808496465231882014571681804675287063670566807002931655858299668 : Int) * (22002962766855131344894770829358769185902846931620178017318749584726772126275289002425114410838230782973528170885927632827765087951114431 : Int) = (-1266864495454984025401136280075850880335260596015373233786990939722339474606131156194591250807580059092256062815939416244058792017786380 : Int) * 2079428157017 * 10581256530843085041418162533640569734206478404504295593436160516334855706918080582385567380262070836962833800204985614333143 := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082E2LogY * q11EdgeS005G021082E2LogH0) = N3.frac (-1266864495454984025401136280075850880335260596015373233786990939722339474606131156194591250807580059092256062815939416244058792017786380) (22002962766855131344894770829358769185902846931620178017318749584726772126275289002425114410838230782973528170885927632827765087951114431) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (22002962766855131344894770829358769185902846931620178017318749584726772126275289002425114410838230782973528170885927632827765087951114431 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (22002962766855131344894770829358769185902846931620178017318749584726772126275289002425114410838230782973528170885927632827765087951114431 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-1266864495454984025401136280075850880335260596015373233786990939722339474606131156194591250807580059092256062815939416244058792017786380 : Int) * (22002962766855131344894770829358769185902846931620178017318749584726772126275289002425114410838230782973528170885927632827765087951114431 : Int) = (-2533728990909968050802272560151701760670521192030746467573981879444678949212262312389182501615160118184512125631878832488117584035572760 : Int) * 1 * 22002962766855131344894770829358769185902846931620178017318749584726772126275289002425114410838230782973528170885927632827765087951114431 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G021082E2LogY * q11EdgeS005G021082E2LogH0)) = N3.frac (-2533728990909968050802272560151701760670521192030746467573981879444678949212262312389182501615160118184512125631878832488117584035572760) (22002962766855131344894770829358769185902846931620178017318749584726772126275289002425114410838230782973528170885927632827765087951114431) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2079428157017 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (6536225759313605260792000271070582572018492350318914313771797793829617979148564373014557728983530001023365798211922219095924717860742970549371801761 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (13591611884536531610382544773449265939256933221666572723682830748333909048890067149019047906891574754774945665730048534051591619996540458103818113742984905106937 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (119595098535 : Int) * (8561711146581563744043518661213499649699767665751645592756869541272114951659288628885858591688725626541498686684002777927832275390625 : Int) * (13591611884536531610382544773449265939256933221666572723682830748333909048890067149019047906891574754774945665730048534051591619996540458103818113742984905106937 : Int) = (1023938688203629944383268133615939773278031697152174999504156295086578836891539385319609305541089473354810146700546404634492824094295052490234375 : Int) * 2079428157017 * 6536225759313605260792000271070582572018492350318914313771797793829617979148564373014557728983530001023365798211922219095924717860742970549371801761 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G021082E2LogY) * q11EdgeS005G021082E2LogP6) = N3.frac (1023938688203629944383268133615939773278031697152174999504156295086578836891539385319609305541089473354810146700546404634492824094295052490234375) (13591611884536531610382544773449265939256933221666572723682830748333909048890067149019047906891574754774945665730048534051591619996540458103818113742984905106937) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2079428157017 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2079428157017 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4324021460195117206338289 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-119595098535 : Int) * (-119595098535 : Int) * (4324021460195117206338289 : Int) = (14302987593596359146225 : Int) * 2079428157017 * 2079428157017 := by decide +kernel
  have hBridge37 : (q11EdgeS005G021082E2LogY * q11EdgeS005G021082E2LogY) = N3.frac (14302987593596359146225) (4324021460195117206338289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G021082E2LogY ^ 2) = (q11EdgeS005G021082E2LogY * q11EdgeS005G021082E2LogY) := pow_two q11EdgeS005G021082E2LogY
  have hBridge39 : (q11EdgeS005G021082E2LogY ^ 2) = N3.frac (14302987593596359146225) (4324021460195117206338289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4324021460195117206338289 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4324021460195117206338289 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4324021460195117206338289 - (14302987593596359146225 : Int) * 1) * (4324021460195117206338289 : Int) = (4309718472601520847192064 : Int) * 1 * 4324021460195117206338289 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G021082E2LogY ^ 2)) = N3.frac (4309718472601520847192064) (4324021460195117206338289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (13591611884536531610382544773449265939256933221666572723682830748333909048890067149019047906891574754774945665730048534051591619996540458103818113742984905106937 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4324021460195117206338289 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (13546653584039861387047619416174980442491792855820535097158245136226050242206769160586290561524628170088733311405485532154820634101702794565612164711612271296512 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4309718472601520847192064 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1023938688203629944383268133615939773278031697152174999504156295086578836891539385319609305541089473354810146700546404634492824094295052490234375 : Int) * 4324021460195117206338289 * (13546653584039861387047619416174980442491792855820535097158245136226050242206769160586290561524628170088733311405485532154820634101702794565612164711612271296512 : Int) = (1023938688203629944383268133615939773278031697152174999504156295086578836891539385319609305541089473354810146700546404634492824094295052490234375 : Int) * 13591611884536531610382544773449265939256933221666572723682830748333909048890067149019047906891574754774945665730048534051591619996540458103818113742984905106937 * (4309718472601520847192064 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G021082E2LogY) * q11EdgeS005G021082E2LogP6) / ((1 : Rat) - (q11EdgeS005G021082E2LogY ^ 2))) = N3.frac (1023938688203629944383268133615939773278031697152174999504156295086578836891539385319609305541089473354810146700546404634492824094295052490234375) (13546653584039861387047619416174980442491792855820535097158245136226050242206769160586290561524628170088733311405485532154820634101702794565612164711612271296512) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (13546653584039861387047619416174980442491792855820535097158245136226050242206769160586290561524628170088733311405485532154820634101702794565612164711612271296512 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (6773326792019930693523809708087490221245896427910267548579122568113025121103384580293145280762314085044366655702742766077410317050851397282806082355806135648256 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1023938688203629944383268133615939773278031697152174999504156295086578836891539385319609305541089473354810146700546404634492824094295052490234375 : Int) * (6773326792019930693523809708087490221245896427910267548579122568113025121103384580293145280762314085044366655702742766077410317050851397282806082355806135648256 : Int) = (1023938688203629944383268133615939773278031697152174999504156295086578836891539385319609305541089473354810146700546404634492824094295052490234375 : Int) * 1 * 13546653584039861387047619416174980442491792855820535097158245136226050242206769160586290561524628170088733311405485532154820634101702794565612164711612271296512 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G021082E2LogY) * q11EdgeS005G021082E2LogP6) / ((1 : Rat) - (q11EdgeS005G021082E2LogY ^ 2)))) = N3.frac (1023938688203629944383268133615939773278031697152174999504156295086578836891539385319609305541089473354810146700546404634492824094295052490234375) (6773326792019930693523809708087490221245896427910267548579122568113025121103384580293145280762314085044366655702742766077410317050851397282806082355806135648256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS005G021082E2LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G021082E2LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G021082E2LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G021082E2LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((489958264621 : Int) * 1099511627776 - (979916529241 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G021082E2LogUp - q11EdgeS005G021082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (979916529241 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (979916529241 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (979916529241 : Int) = (1 : Int) * 1099511627776 * (979916529241 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G021082E2LogUp - q11EdgeS005G021082E2LogDown) / q11EdgeS005G021082E2LogDown) = N3.frac (1) (979916529241) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (22002962766855131344894770829358769185902846931620178017318749584726772126275289002425114410838230782973528170885927632827765087951114431 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (6773326792019930693523809708087490221245896427910267548579122568113025121103384580293145280762314085044366655702742766077410317050851397282806082355806135648256 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (47413287544139514854666667956612431548721274995371872840053857976791175847723692062052016965336198595310566589919199362541872219355959780979642576490642949537792 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-2533728990909968050802272560151701760670521192030746467573981879444678949212262312389182501615160118184512125631878832488117584035572760 : Int) * 6773326792019930693523809708087490221245896427910267548579122568113025121103384580293145280762314085044366655702742766077410317050851397282806082355806135648256 - (1023938688203629944383268133615939773278031697152174999504156295086578836891539385319609305541089473354810146700546404634492824094295052490234375 : Int) * 22002962766855131344894770829358769185902846931620178017318749584726772126275289002425114410838230782973528170885927632827765087951114431) * (47413287544139514854666667956612431548721274995371872840053857976791175847723692062052016965336198595310566589919199362541872219355959780979642576490642949537792 : Int) = (-5459829318345357270890640365227697844783568339441046389009653055164777966276056187791851794188721735941809258858750896406368091246384947219614630258135414928945 : Int) * 22002962766855131344894770829358769185902846931620178017318749584726772126275289002425114410838230782973528170885927632827765087951114431 * 6773326792019930693523809708087490221245896427910267548579122568113025121103384580293145280762314085044366655702742766077410317050851397282806082355806135648256 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G021082E2LogY * q11EdgeS005G021082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082E2LogY) * q11EdgeS005G021082E2LogP6) / ((1 : Rat) - (q11EdgeS005G021082E2LogY ^ 2))))) = N3.frac (-5459829318345357270890640365227697844783568339441046389009653055164777966276056187791851794188721735941809258858750896406368091246384947219614630258135414928945) (47413287544139514854666667956612431548721274995371872840053857976791175847723692062052016965336198595310566589919199362541872219355959780979642576490642949537792) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G021082E2LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (47413287544139514854666667956612431548721274995371872840053857976791175847723692062052016965336198595310566589919199362541872219355959780979642576490642949537792 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (22608417293615109851201375940614906095848691461263595981623581875224674152242513686204918368023013398795398039779281312247215375593166246881314552541085696000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-5459829318345357270890640365227697844783568339441046389009653055164777966276056187791851794188721735941809258858750896406368091246384947219614630258135414928945 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 47413287544139514854666667956612431548721274995371872840053857976791175847723692062052016965336198595310566589919199362541872219355959780979642576490642949537792) * (22608417293615109851201375940614906095848691461263595981623581875224674152242513686204918368023013398795398039779281312247215375593166246881314552541085696000000000000000000000 : Int) = (28738471911550139977469809762784019025715968431495161393996567494920402584414164584114756300495077461140334045846052162363434748870039238219641657063493026033068165407913645339 : Int) * 47413287544139514854666667956612431548721274995371872840053857976791175847723692062052016965336198595310566589919199362541872219355959780979642576490642949537792 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G021082E2LogY * q11EdgeS005G021082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082E2LogY) * q11EdgeS005G021082E2LogP6) / ((1 : Rat) - (q11EdgeS005G021082E2LogY ^ 2))))) + ((q11EdgeS005G021082E2LogK : Rat) * L2.lo)) = N3.frac (28738471911550139977469809762784019025715968431495161393996567494920402584414164584114756300495077461140334045846052162363434748870039238219641657063493026033068165407913645339) (22608417293615109851201375940614906095848691461263595981623581875224674152242513686204918368023013398795398039779281312247215375593166246881314552541085696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (22002962766855131344894770829358769185902846931620178017318749584726772126275289002425114410838230782973528170885927632827765087951114431 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (6773326792019930693523809708087490221245896427910267548579122568113025121103384580293145280762314085044366655702742766077410317050851397282806082355806135648256 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (47413287544139514854666667956612431548721274995371872840053857976791175847723692062052016965336198595310566589919199362541872219355959780979642576490642949537792 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-2533728990909968050802272560151701760670521192030746467573981879444678949212262312389182501615160118184512125631878832488117584035572760 : Int) * 6773326792019930693523809708087490221245896427910267548579122568113025121103384580293145280762314085044366655702742766077410317050851397282806082355806135648256 + (1023938688203629944383268133615939773278031697152174999504156295086578836891539385319609305541089473354810146700546404634492824094295052490234375 : Int) * 22002962766855131344894770829358769185902846931620178017318749584726772126275289002425114410838230782973528170885927632827765087951114431) * (47413287544139514854666667956612431548721274995371872840053857976791175847723692062052016965336198595310566589919199362541872219355959780979642576490642949537792 : Int) = (-5459829318345342935749005514408476479029697716284220496565892924714784908087924975688135312637327261411531683606123929064314283596720064320077310127400551647695 : Int) * 22002962766855131344894770829358769185902846931620178017318749584726772126275289002425114410838230782973528170885927632827765087951114431 * 6773326792019930693523809708087490221245896427910267548579122568113025121103384580293145280762314085044366655702742766077410317050851397282806082355806135648256 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G021082E2LogY * q11EdgeS005G021082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082E2LogY) * q11EdgeS005G021082E2LogP6) / ((1 : Rat) - (q11EdgeS005G021082E2LogY ^ 2))))) = N3.frac (-5459829318345342935749005514408476479029697716284220496565892924714784908087924975688135312637327261411531683606123929064314283596720064320077310127400551647695) (47413287544139514854666667956612431548721274995371872840053857976791175847723692062052016965336198595310566589919199362541872219355959780979642576490642949537792) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (47413287544139514854666667956612431548721274995371872840053857976791175847723692062052016965336198595310566589919199362541872219355959780979642576490642949537792 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (979916529241 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (47413287544139514854666667956612431548721274995371872840053857976791175847723692062052016965336198595310566589919199362541872219355959780979642576490642949537792 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-5459829318345342935749005514408476479029697716284220496565892924714784908087924975688135312637327261411531683606123929064314283596720064320077310127400551647695 : Int) * 979916529241 + (1 : Int) * 47413287544139514854666667956612431548721274995371872840053857976791175847723692062052016965336198595310566589919199362541872219355959780979642576490642949537792) * (47413287544139514854666667956612431548721274995371872840053857976791175847723692062052016965336198595310566589919199362541872219355959780979642576490642949537792 : Int) = (-5459829318296957908933646301917669419945660232608436677401936386921206846738029261190600977375444723896724126916525579174937127229555675428674762861916443576783 : Int) * 47413287544139514854666667956612431548721274995371872840053857976791175847723692062052016965336198595310566589919199362541872219355959780979642576490642949537792 * 979916529241 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G021082E2LogY * q11EdgeS005G021082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082E2LogY) * q11EdgeS005G021082E2LogP6) / ((1 : Rat) - (q11EdgeS005G021082E2LogY ^ 2))))) + ((q11EdgeS005G021082E2LogUp - q11EdgeS005G021082E2LogDown) / q11EdgeS005G021082E2LogDown)) = N3.frac (-5459829318296957908933646301917669419945660232608436677401936386921206846738029261190600977375444723896724126916525579174937127229555675428674762861916443576783) (47413287544139514854666667956612431548721274995371872840053857976791175847723692062052016965336198595310566589919199362541872219355959780979642576490642949537792) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G021082E2LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (47413287544139514854666667956612431548721274995371872840053857976791175847723692062052016965336198595310566589919199362541872219355959780979642576490642949537792 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (22608417293615109851201375940614906095848691461263595981623581875224674152242513686204918368023013398795398039779281312247215375593166246881314552541085696000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-5459829318296957908933646301917669419945660232608436677401936386921206846738029261190600977375444723896724126916525579174937127229555675428674762861916443576783 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 47413287544139514854666667956612431548721274995371872840053857976791175847723692062052016965336198595310566589919199362541872219355959780979642576490642949537792) * (22608417293615109851201375940614906095848691461263595981623581875224674152242513686204918368023013398795398039779281312247215375593166246881314552541085696000000000000000000000 : Int) = (28738471911573218591729444085140389691527145419498813286994861952467740529025778164129382406999863187768250937837141847051074031667217349542055870165323933336936118304499722981 : Int) * 47413287544139514854666667956612431548721274995371872840053857976791175847723692062052016965336198595310566589919199362541872219355959780979642576490642949537792 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G021082E2LogY * q11EdgeS005G021082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082E2LogY) * q11EdgeS005G021082E2LogP6) / ((1 : Rat) - (q11EdgeS005G021082E2LogY ^ 2))))) + ((q11EdgeS005G021082E2LogUp - q11EdgeS005G021082E2LogDown) / q11EdgeS005G021082E2LogDown)) + ((q11EdgeS005G021082E2LogK : Rat) * L2.hi)) = N3.frac (28738471911573218591729444085140389691527145419498813286994861952467740529025778164129382406999863187768250937837141847051074031667217349542055870165323933336936118304499722981) (22608417293615109851201375940614906095848691461263595981623581875224674152242513686204918368023013398795398039779281312247215375593166246881314552541085696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (22608417293615109851201375940614906095848691461263595981623581875224674152242513686204918368023013398795398039779281312247215375593166246881314552541085696000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1397633616758 : Int) * 22608417293615109851201375940614906095848691461263595981623581875224674152242513686204918368023013398795398039779281312247215375593166246881314552541085696000000000000000000000 ≤ (28738471911550139977469809762784019025715968431495161393996567494920402584414164584114756300495077461140334045846052162363434748870039238219641657063493026033068165407913645339 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (28738471911550139977469809762784019025715968431495161393996567494920402584414164584114756300495077461140334045846052162363434748870039238219641657063493026033068165407913645339 : Int) * 1099511627776 < ((1397633616758 : Int)+1) * 22608417293615109851201375940614906095848691461263595981623581875224674152242513686204918368023013398795398039779281312247215375593166246881314552541085696000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G021082E2LogY * q11EdgeS005G021082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082E2LogY) * q11EdgeS005G021082E2LogP6) / ((1 : Rat) - (q11EdgeS005G021082E2LogY ^ 2))))) + ((q11EdgeS005G021082E2LogK : Rat) * L2.lo))) = N3.frac (1397633616758) 1099511627776 := root129_rdn_cert (1397633616758 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (22608417293615109851201375940614906095848691461263595981623581875224674152242513686204918368023013398795398039779281312247215375593166246881314552541085696000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1397633616760 : Int)-1) * 22608417293615109851201375940614906095848691461263595981623581875224674152242513686204918368023013398795398039779281312247215375593166246881314552541085696000000000000000000000 < (28738471911573218591729444085140389691527145419498813286994861952467740529025778164129382406999863187768250937837141847051074031667217349542055870165323933336936118304499722981 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (28738471911573218591729444085140389691527145419498813286994861952467740529025778164129382406999863187768250937837141847051074031667217349542055870165323933336936118304499722981 : Int) * 1099511627776 ≤ (1397633616760 : Int) * 22608417293615109851201375940614906095848691461263595981623581875224674152242513686204918368023013398795398039779281312247215375593166246881314552541085696000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G021082E2LogY * q11EdgeS005G021082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082E2LogY) * q11EdgeS005G021082E2LogP6) / ((1 : Rat) - (q11EdgeS005G021082E2LogY ^ 2))))) + ((q11EdgeS005G021082E2LogUp - q11EdgeS005G021082E2LogDown) / q11EdgeS005G021082E2LogDown)) + ((q11EdgeS005G021082E2LogK : Rat) * L2.hi))) = N3.frac (1397633616760) 1099511627776 := root129_rup_cert (1397633616760 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G021082E2LogPositive.lo = N3.frac (698816808379) (549755813888) := by simp only [q11EdgeS005G021082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G021082E2LogPositive.hi = N3.frac (174704202095) (137438953472) := by simp only [q11EdgeS005G021082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1397633616758 : Int) * 549755813888 = (698816808379 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G021082E2LogY * q11EdgeS005G021082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082E2LogY) * q11EdgeS005G021082E2LogP6) / ((1 : Rat) - (q11EdgeS005G021082E2LogY ^ 2))))) + ((q11EdgeS005G021082E2LogK : Rat) * L2.lo))) = q11EdgeS005G021082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1397633616760 : Int) * 137438953472 = (174704202095 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G021082E2LogY * q11EdgeS005G021082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082E2LogY) * q11EdgeS005G021082E2LogP6) / ((1 : Rat) - (q11EdgeS005G021082E2LogY ^ 2))))) + ((q11EdgeS005G021082E2LogUp - q11EdgeS005G021082E2LogDown) / q11EdgeS005G021082E2LogDown)) + ((q11EdgeS005G021082E2LogK : Rat) * L2.hi))) = q11EdgeS005G021082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G021082E2LogValue : QI := ⟨((698816808379 : Rat) / 549755813888), ((174704202095 : Rat) / 137438953472)⟩
theorem q11EdgeS005G021082E2LogValue_exact : logI q11EdgeS005G021082E2LogArgument = q11EdgeS005G021082E2LogValue := by
  refine q11LogI082_exact q11EdgeS005G021082E2LogArgument q11EdgeS005G021082E2LogK q11EdgeS005G021082E2LogPositive q11EdgeS005G021082E2LogValue q11EdgeS005G021082E2LogK_exact q11EdgeS005G021082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082E2LogArgument = N3.frac (2407966452703488705962844375492880449796403921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (675462408030653980970098047889188498025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 675462408030653980970098047889188498025000000 < (2407966452703488705962844375492880449796403921 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G021082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082E2LogPositive.lo = N3.frac (698816808379) (549755813888) := by simp only [q11EdgeS005G021082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G021082E2LogPositive.hi = N3.frac (174704202095) (137438953472) := by simp only [q11EdgeS005G021082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G021082E2LogValue.lo = N3.frac (698816808379) (549755813888) := by simp only [q11EdgeS005G021082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G021082E2LogValue.hi = N3.frac (174704202095) (137438953472) := by simp only [q11EdgeS005G021082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (698816808379 : Int) * 549755813888 = (698816808379 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G021082E2LogPositive.lo = q11EdgeS005G021082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (174704202095 : Int) * 137438953472 = (174704202095 : Int) * 137438953472 := by decide +kernel
  have hBridge20 : q11EdgeS005G021082E2LogPositive.hi = q11EdgeS005G021082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G021082E2AtanMagnitude : Rat := ((43099966150796798150839 : Rat) / 23459739352850000000000)
def q11EdgeS005G021082E2AtanReduced : Rat := ((23459739352850000000000 : Rat) / 43099966150796798150839)
def q11EdgeS005G021082E2AtanRatio : Rat := ((3819512554903201849161 : Rat) / 109659671654443596301678)
def q11EdgeS005G021082E2AtanDown : Rat := ((19148326833 : Rat) / 549755813888)
def q11EdgeS005G021082E2AtanUp : Rat := ((38296653667 : Rat) / 1099511627776)
def q11EdgeS005G021082E2AtanIndex : Nat := 2
theorem q11EdgeS005G021082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G021082E2AtanArgument = q11EdgeS005G021082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS005G021082E2AtanArgument = N3.frac (-43099966150796798150839) (23459739352850000000000) := by simp only [q11EdgeS005G021082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-43099966150796798150839 : Int) * 1 < (0 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G021082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G021082E2AtanArgument) = N3.frac (43099966150796798150839) (23459739352850000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-43099966150796798150839) (23459739352850000000000))
  have hBridge8 : q11EdgeS005G021082E2AtanMagnitude = N3.frac (43099966150796798150839) (23459739352850000000000) := by simp only [q11EdgeS005G021082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (43099966150796798150839 : Int) * 23459739352850000000000 = (43099966150796798150839 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G021082E2AtanArgument) = q11EdgeS005G021082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G021082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS005G021082E2AtanMagnitude = q11EdgeS005G021082E2AtanReduced := by
  have hBridge1 : q11EdgeS005G021082E2AtanMagnitude = N3.frac (43099966150796798150839) (23459739352850000000000) := by simp only [q11EdgeS005G021082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 23459739352850000000000 < (43099966150796798150839 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G021082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (43099966150796798150839 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (43099966150796798150839 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 23459739352850000000000 * (43099966150796798150839 : Int) = (23459739352850000000000 : Int) * 1 * (43099966150796798150839 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G021082E2AtanMagnitude) = N3.frac (23459739352850000000000) (43099966150796798150839) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G021082E2AtanReduced = N3.frac (23459739352850000000000) (43099966150796798150839) := by simp only [q11EdgeS005G021082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (43099966150796798150839 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (43099966150796798150839 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (23459739352850000000000 : Int) * 43099966150796798150839 = (23459739352850000000000 : Int) * 43099966150796798150839 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G021082E2AtanMagnitude) = q11EdgeS005G021082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G021082E2AtanIndex_exact : atIdx q11EdgeS005G021082E2AtanReduced = q11EdgeS005G021082E2AtanIndex := by
  have hBridge1 : q11EdgeS005G021082E2AtanReduced = N3.frac (23459739352850000000000) (43099966150796798150839) := by simp only [q11EdgeS005G021082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (43099966150796798150839 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 43099966150796798150839 ≤ (23459739352850000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G021082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (43099966150796798150839 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 43099966150796798150839 ≤ (23459739352850000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G021082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (43099966150796798150839 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (23459739352850000000000 : Int) * 8 < (5 : Int) * 43099966150796798150839 := by decide +kernel
  have hBridge37 : q11EdgeS005G021082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G021082E2AtanIndex]
theorem q11EdgeS005G021082E2AtanRatio_exact : (q11EdgeS005G021082E2AtanReduced - (q11EdgeS005G021082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS005G021082E2AtanReduced * ((q11EdgeS005G021082E2AtanIndex : Rat) / 4)) = q11EdgeS005G021082E2AtanRatio := by
  have hBridge1 : q11EdgeS005G021082E2AtanReduced = N3.frac (23459739352850000000000) (43099966150796798150839) := by simp only [q11EdgeS005G021082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G021082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G021082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G021082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G021082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (43099966150796798150839 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (86199932301593596301678 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((23459739352850000000000 : Int) * 2 - (1 : Int) * 43099966150796798150839) * (86199932301593596301678 : Int) = (3819512554903201849161 : Int) * 43099966150796798150839 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G021082E2AtanReduced - ((q11EdgeS005G021082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (3819512554903201849161) (86199932301593596301678) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (43099966150796798150839 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (43099966150796798150839 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (23459739352850000000000 : Int) * (1 : Int) * (43099966150796798150839 : Int) = (11729869676425000000000 : Int) * 43099966150796798150839 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082E2AtanReduced * ((q11EdgeS005G021082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (11729869676425000000000) (43099966150796798150839) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (43099966150796798150839 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (43099966150796798150839 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 43099966150796798150839 + (11729869676425000000000 : Int) * 1) * (43099966150796798150839 : Int) = (54829835827221798150839 : Int) * 1 * 43099966150796798150839 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G021082E2AtanReduced * ((q11EdgeS005G021082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (54829835827221798150839) (43099966150796798150839) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (86199932301593596301678 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (43099966150796798150839 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (109659671654443596301678 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (54829835827221798150839 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (3819512554903201849161 : Int) * 43099966150796798150839 * (109659671654443596301678 : Int) = (3819512554903201849161 : Int) * 86199932301593596301678 * (54829835827221798150839 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G021082E2AtanReduced - ((q11EdgeS005G021082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G021082E2AtanReduced * ((q11EdgeS005G021082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3819512554903201849161) (109659671654443596301678) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G021082E2AtanRatio = N3.frac (3819512554903201849161) (109659671654443596301678) := by simp only [q11EdgeS005G021082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (109659671654443596301678 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (109659671654443596301678 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (3819512554903201849161 : Int) * 109659671654443596301678 = (3819512554903201849161 : Int) * 109659671654443596301678 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G021082E2AtanReduced - ((q11EdgeS005G021082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G021082E2AtanReduced * ((q11EdgeS005G021082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G021082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G021082E2AtanDown_exact : rdn q11EdgeS005G021082E2AtanRatio = q11EdgeS005G021082E2AtanDown := by
  have hBridge1 : q11EdgeS005G021082E2AtanRatio = N3.frac (3819512554903201849161) (109659671654443596301678) := by simp only [q11EdgeS005G021082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (109659671654443596301678 : Nat) := by decide +kernel
  have hInt3 : (38296653666 : Int) * 109659671654443596301678 ≤ (3819512554903201849161 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (3819512554903201849161 : Int) * 1099511627776 < ((38296653666 : Int)+1) * 109659671654443596301678 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G021082E2AtanRatio) = N3.frac (38296653666) 1099511627776 := root129_rdn_cert (38296653666 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G021082E2AtanDown = N3.frac (19148326833) (549755813888) := by simp only [q11EdgeS005G021082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (38296653666 : Int) * 549755813888 = (19148326833 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G021082E2AtanRatio) = q11EdgeS005G021082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G021082E2AtanUp_exact : rup q11EdgeS005G021082E2AtanRatio = q11EdgeS005G021082E2AtanUp := by
  have hBridge1 : q11EdgeS005G021082E2AtanRatio = N3.frac (3819512554903201849161) (109659671654443596301678) := by simp only [q11EdgeS005G021082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (109659671654443596301678 : Nat) := by decide +kernel
  have hInt3 : ((38296653667 : Int)-1) * 109659671654443596301678 < (3819512554903201849161 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (3819512554903201849161 : Int) * 1099511627776 ≤ (38296653667 : Int) * 109659671654443596301678 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G021082E2AtanRatio) = N3.frac (38296653667) 1099511627776 := root129_rup_cert (38296653667 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G021082E2AtanUp = N3.frac (38296653667) (1099511627776) := by simp only [q11EdgeS005G021082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (38296653667 : Int) * 1099511627776 = (38296653667 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G021082E2AtanRatio) = q11EdgeS005G021082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G021082E2AtanH0 : Rat := ((970473109633596938263324419249635170990308932590520570263119880444558186995023345970323434819715440822340246930158628413 : Rat) / (385 * 2 ^ 390))
def q11EdgeS005G021082E2AtanH1 : Rat := ((3209988018475669379972205128394303889956397070756599344492859582909561289126049288821131230500329 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS005G021082E2AtanH2 : Rat := ((2123897551617993861853048062465460935326761422809103543575330608370592893 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G021082E2AtanH3 : Rat := ((1003835226788569369466063442420085320953091207495 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G021082E2AtanH4 : Rat := ((3321246078155699740152983 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G021082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G021082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G021082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G021082E2AtanP1 : Rat := ((366658420503387809889 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G021082E2AtanP2 : Rat := ((134438397326039158295721517904844006192321 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G021082E2AtanP3 : Rat := ((49292970418572393033781190280528054354116758174161222319662369 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G021082E2AtanP4 : Rat := ((18073682675593972707313638393250606942913161851401223949279795284083044192839367041 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G021082E2AtanP5 : Rat := ((6626867942512730133082752691064058649128098070152081753198136466427311499469491830886543971150000468449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G021082E2AtanP6 : Rat := ((2429796932686253000487618608150918244230800320395052642284322578621110416554304425048099489844138889638265727093866154692161 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G021082E2AtanH6_exact : hsum (-q11EdgeS005G021082E2AtanDown ^ 2) 6 0 = q11EdgeS005G021082E2AtanH6 := by
  have hBridge1 : q11EdgeS005G021082E2AtanDown = N3.frac (19148326833) (549755813888) := by simp only [q11EdgeS005G021082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19148326833 : Int) * (19148326833 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (366658420503387809889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G021082E2AtanDown * q11EdgeS005G021082E2AtanDown) = N3.frac (366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082E2AtanDown ^ 2) = (q11EdgeS005G021082E2AtanDown * q11EdgeS005G021082E2AtanDown) := pow_two q11EdgeS005G021082E2AtanDown
  have hBridge8 : (q11EdgeS005G021082E2AtanDown ^ 2) = N3.frac (366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082E2AtanDown ^ 2)) = N3.frac (-366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G021082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G021082E2AtanH5_exact : hsum (-q11EdgeS005G021082E2AtanDown ^ 2) 5 1 = q11EdgeS005G021082E2AtanH5 := by
  have hBridge1 : q11EdgeS005G021082E2AtanDown = N3.frac (19148326833) (549755813888) := by simp only [q11EdgeS005G021082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19148326833 : Int) * (19148326833 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (366658420503387809889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G021082E2AtanDown * q11EdgeS005G021082E2AtanDown) = N3.frac (366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082E2AtanDown ^ 2) = (q11EdgeS005G021082E2AtanDown * q11EdgeS005G021082E2AtanDown) := pow_two q11EdgeS005G021082E2AtanDown
  have hBridge8 : (q11EdgeS005G021082E2AtanDown ^ 2) = N3.frac (366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082E2AtanDown ^ 2)) = N3.frac (-366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-366658420503387809889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G021082E2AtanDown ^ 2)) * q11EdgeS005G021082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G021082E2AtanDown ^ 2)) * q11EdgeS005G021082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G021082E2AtanDown ^ 2)) * q11EdgeS005G021082E2AtanH6)) = q11EdgeS005G021082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082E2AtanDown ^ 2) 5 0 q11EdgeS005G021082E2AtanH6 q11EdgeS005G021082E2AtanH5 q11EdgeS005G021082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8cd7bf0ab147db0c : q11EdgeS005G021082E2AtanH4 = N3.frac (3321246078155699740152983) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G021082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082E2AtanH4_exact : hsum (-q11EdgeS005G021082E2AtanDown ^ 2) 4 2 = q11EdgeS005G021082E2AtanH4 := by
  have hBridge1 : q11EdgeS005G021082E2AtanDown = N3.frac (19148326833) (549755813888) := by simp only [q11EdgeS005G021082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19148326833 : Int) * (19148326833 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (366658420503387809889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G021082E2AtanDown * q11EdgeS005G021082E2AtanDown) = N3.frac (366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082E2AtanDown ^ 2) = (q11EdgeS005G021082E2AtanDown * q11EdgeS005G021082E2AtanDown) := pow_two q11EdgeS005G021082E2AtanDown
  have hBridge8 : (q11EdgeS005G021082E2AtanDown ^ 2) = N3.frac (366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082E2AtanDown ^ 2)) = N3.frac (-366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082E2AtanH4 = N3.frac (3321246078155699740152983) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8cd7bf0ab147db0c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-366658420503387809889 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-366658420503387809889 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G021082E2AtanDown ^ 2)) * q11EdgeS005G021082E2AtanH5) = N3.frac (-366658420503387809889) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-366658420503387809889 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321246078155699740152983 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G021082E2AtanDown ^ 2)) * q11EdgeS005G021082E2AtanH5)) = N3.frac (3321246078155699740152983) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321246078155699740152983 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321246078155699740152983 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G021082E2AtanDown ^ 2)) * q11EdgeS005G021082E2AtanH5)) = q11EdgeS005G021082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082E2AtanDown ^ 2) 4 1 q11EdgeS005G021082E2AtanH5 q11EdgeS005G021082E2AtanH4 q11EdgeS005G021082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4db2d4dd9bd456c0 : q11EdgeS005G021082E2AtanH3 = N3.frac (1003835226788569369466063442420085320953091207495) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G021082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082E2AtanH3_exact : hsum (-q11EdgeS005G021082E2AtanDown ^ 2) 3 3 = q11EdgeS005G021082E2AtanH3 := by
  have hBridge1 : q11EdgeS005G021082E2AtanDown = N3.frac (19148326833) (549755813888) := by simp only [q11EdgeS005G021082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19148326833 : Int) * (19148326833 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (366658420503387809889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G021082E2AtanDown * q11EdgeS005G021082E2AtanDown) = N3.frac (366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082E2AtanDown ^ 2) = (q11EdgeS005G021082E2AtanDown * q11EdgeS005G021082E2AtanDown) := pow_two q11EdgeS005G021082E2AtanDown
  have hBridge8 : (q11EdgeS005G021082E2AtanDown ^ 2) = N3.frac (366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082E2AtanDown ^ 2)) = N3.frac (-366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082E2AtanH3 = N3.frac (1003835226788569369466063442420085320953091207495) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4db2d4dd9bd456c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082E2AtanH4 = N3.frac (3321246078155699740152983) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8cd7bf0ab147db0c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-366658420503387809889 : Int) * (3321246078155699740152983 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-135306982346626685567125724622750722908916543 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082E2AtanDown ^ 2)) * q11EdgeS005G021082E2AtanH4) = N3.frac (-135306982346626685567125724622750722908916543) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-135306982346626685567125724622750722908916543 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003835226788569369466063442420085320953091207495 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G021082E2AtanDown ^ 2)) * q11EdgeS005G021082E2AtanH4)) = N3.frac (1003835226788569369466063442420085320953091207495) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003835226788569369466063442420085320953091207495 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003835226788569369466063442420085320953091207495 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G021082E2AtanDown ^ 2)) * q11EdgeS005G021082E2AtanH4)) = q11EdgeS005G021082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082E2AtanDown ^ 2) 3 2 q11EdgeS005G021082E2AtanH4 q11EdgeS005G021082E2AtanH3 q11EdgeS005G021082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5c819fce3747b4ae : q11EdgeS005G021082E2AtanH2 = N3.frac (2123897551617993861853048062465460935326761422809103543575330608370592893) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G021082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082E2AtanH2_exact : hsum (-q11EdgeS005G021082E2AtanDown ^ 2) 2 4 = q11EdgeS005G021082E2AtanH2 := by
  have hBridge1 : q11EdgeS005G021082E2AtanDown = N3.frac (19148326833) (549755813888) := by simp only [q11EdgeS005G021082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19148326833 : Int) * (19148326833 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (366658420503387809889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G021082E2AtanDown * q11EdgeS005G021082E2AtanDown) = N3.frac (366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082E2AtanDown ^ 2) = (q11EdgeS005G021082E2AtanDown * q11EdgeS005G021082E2AtanDown) := pow_two q11EdgeS005G021082E2AtanDown
  have hBridge8 : (q11EdgeS005G021082E2AtanDown ^ 2) = N3.frac (366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082E2AtanDown ^ 2)) = N3.frac (-366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082E2AtanH2 = N3.frac (2123897551617993861853048062465460935326761422809103543575330608370592893) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5c819fce3747b4ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082E2AtanH3 = N3.frac (1003835226788569369466063442420085320953091207495) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4db2d4dd9bd456c0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-366658420503387809889 : Int) * (1003835226788569369466063442420085320953091207495 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-368064638699956935371348623172580805636028123875103082945370511918055 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082E2AtanDown ^ 2)) * q11EdgeS005G021082E2AtanH3) = N3.frac (-368064638699956935371348623172580805636028123875103082945370511918055) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-368064638699956935371348623172580805636028123875103082945370511918055 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2123897551617993861853048062465460935326761422809103543575330608370592893 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G021082E2AtanDown ^ 2)) * q11EdgeS005G021082E2AtanH3)) = N3.frac (2123897551617993861853048062465460935326761422809103543575330608370592893) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2123897551617993861853048062465460935326761422809103543575330608370592893 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2123897551617993861853048062465460935326761422809103543575330608370592893 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G021082E2AtanDown ^ 2)) * q11EdgeS005G021082E2AtanH3)) = q11EdgeS005G021082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082E2AtanDown ^ 2) 2 3 q11EdgeS005G021082E2AtanH3 q11EdgeS005G021082E2AtanH2 q11EdgeS005G021082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fd07ddca008929c2 : q11EdgeS005G021082E2AtanH1 = N3.frac (3209988018475669379972205128394303889956397070756599344492859582909561289126049288821131230500329) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G021082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082E2AtanH1_exact : hsum (-q11EdgeS005G021082E2AtanDown ^ 2) 1 5 = q11EdgeS005G021082E2AtanH1 := by
  have hBridge1 : q11EdgeS005G021082E2AtanDown = N3.frac (19148326833) (549755813888) := by simp only [q11EdgeS005G021082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19148326833 : Int) * (19148326833 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (366658420503387809889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G021082E2AtanDown * q11EdgeS005G021082E2AtanDown) = N3.frac (366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082E2AtanDown ^ 2) = (q11EdgeS005G021082E2AtanDown * q11EdgeS005G021082E2AtanDown) := pow_two q11EdgeS005G021082E2AtanDown
  have hBridge8 : (q11EdgeS005G021082E2AtanDown ^ 2) = N3.frac (366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082E2AtanDown ^ 2)) = N3.frac (-366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082E2AtanH1 = N3.frac (3209988018475669379972205128394303889956397070756599344492859582909561289126049288821131230500329) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fd07ddca008929c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082E2AtanH2 = N3.frac (2123897551617993861853048062465460935326761422809103543575330608370592893) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5c819fce3747b4ae
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-366658420503387809889 : Int) * (2123897551617993861853048062465460935326761422809103543575330608370592893 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-778744921587266209894328133249698298442175772945161770102820034774615116247387787279698518877 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082E2AtanDown ^ 2)) * q11EdgeS005G021082E2AtanH2) = N3.frac (-778744921587266209894328133249698298442175772945161770102820034774615116247387787279698518877) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-778744921587266209894328133249698298442175772945161770102820034774615116247387787279698518877 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3209988018475669379972205128394303889956397070756599344492859582909561289126049288821131230500329 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G021082E2AtanDown ^ 2)) * q11EdgeS005G021082E2AtanH2)) = N3.frac (3209988018475669379972205128394303889956397070756599344492859582909561289126049288821131230500329) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3209988018475669379972205128394303889956397070756599344492859582909561289126049288821131230500329 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3209988018475669379972205128394303889956397070756599344492859582909561289126049288821131230500329 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G021082E2AtanDown ^ 2)) * q11EdgeS005G021082E2AtanH2)) = q11EdgeS005G021082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082E2AtanDown ^ 2) 1 4 q11EdgeS005G021082E2AtanH2 q11EdgeS005G021082E2AtanH1 q11EdgeS005G021082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cee6e0e850ffec90 : q11EdgeS005G021082E2AtanH0 = N3.frac (970473109633596938263324419249635170990308932590520570263119880444558186995023345970323434819715440822340246930158628413) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G021082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082E2AtanH0_exact : hsum (-q11EdgeS005G021082E2AtanDown ^ 2) 0 6 = q11EdgeS005G021082E2AtanH0 := by
  have hBridge1 : q11EdgeS005G021082E2AtanDown = N3.frac (19148326833) (549755813888) := by simp only [q11EdgeS005G021082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19148326833 : Int) * (19148326833 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (366658420503387809889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G021082E2AtanDown * q11EdgeS005G021082E2AtanDown) = N3.frac (366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082E2AtanDown ^ 2) = (q11EdgeS005G021082E2AtanDown * q11EdgeS005G021082E2AtanDown) := pow_two q11EdgeS005G021082E2AtanDown
  have hBridge8 : (q11EdgeS005G021082E2AtanDown ^ 2) = N3.frac (366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082E2AtanDown ^ 2)) = N3.frac (-366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082E2AtanH0 = N3.frac (970473109633596938263324419249635170990308932590520570263119880444558186995023345970323434819715440822340246930158628413) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cee6e0e850ffec90
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082E2AtanH1 = N3.frac (3209988018475669379972205128394303889956397070756599344492859582909561289126049288821131230500329) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fd07ddca008929c2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-366658420503387809889 : Int) * (3209988018475669379972205128394303889956397070756599344492859582909561289126049288821131230500329 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-392323045563029527231128817903473166855843033748035635126069036056397454667923494924085700648880567135066751001317827 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082E2AtanDown ^ 2)) * q11EdgeS005G021082E2AtanH1) = N3.frac (-392323045563029527231128817903473166855843033748035635126069036056397454667923494924085700648880567135066751001317827) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-392323045563029527231128817903473166855843033748035635126069036056397454667923494924085700648880567135066751001317827 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970473109633596938263324419249635170990308932590520570263119880444558186995023345970323434819715440822340246930158628413 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G021082E2AtanDown ^ 2)) * q11EdgeS005G021082E2AtanH1)) = N3.frac (970473109633596938263324419249635170990308932590520570263119880444558186995023345970323434819715440822340246930158628413) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970473109633596938263324419249635170990308932590520570263119880444558186995023345970323434819715440822340246930158628413 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970473109633596938263324419249635170990308932590520570263119880444558186995023345970323434819715440822340246930158628413 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G021082E2AtanDown ^ 2)) * q11EdgeS005G021082E2AtanH1)) = q11EdgeS005G021082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082E2AtanDown ^ 2) 0 5 q11EdgeS005G021082E2AtanH1 q11EdgeS005G021082E2AtanH0 q11EdgeS005G021082E2AtanH1_exact hBridge33
theorem q11EdgeS005G021082E2AtanP0_exact : (q11EdgeS005G021082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G021082E2AtanP0 := by
  have hBridge1 : q11EdgeS005G021082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G021082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9657bbe44c30eb15 : q11EdgeS005G021082E2AtanP1 = N3.frac (366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G021082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082E2AtanP1_exact : (q11EdgeS005G021082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G021082E2AtanP1 := by
  have hBridge1 : q11EdgeS005G021082E2AtanP1 = N3.frac (366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9657bbe44c30eb15
  have hBridge2 : q11EdgeS005G021082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082E2AtanDown = N3.frac (19148326833) (549755813888) := by simp only [q11EdgeS005G021082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19148326833 : Int) * (19148326833 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (366658420503387809889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G021082E2AtanDown * q11EdgeS005G021082E2AtanDown) = N3.frac (366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082E2AtanDown ^ 2) = (q11EdgeS005G021082E2AtanDown * q11EdgeS005G021082E2AtanDown) := pow_two q11EdgeS005G021082E2AtanDown
  have hBridge10 : (q11EdgeS005G021082E2AtanDown ^ 2) = N3.frac (366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (366658420503387809889 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (366658420503387809889 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082E2AtanP0 * (q11EdgeS005G021082E2AtanDown ^ 2)) = N3.frac (366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (366658420503387809889 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (366658420503387809889 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082E2AtanP0 * (q11EdgeS005G021082E2AtanDown ^ 2)) = q11EdgeS005G021082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082E2AtanDown ^ 2) 0 q11EdgeS005G021082E2AtanP0 q11EdgeS005G021082E2AtanP1 q11EdgeS005G021082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_41157db541d0098e : q11EdgeS005G021082E2AtanP2 = N3.frac (134438397326039158295721517904844006192321) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G021082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082E2AtanP2_exact : (q11EdgeS005G021082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G021082E2AtanP2 := by
  have hBridge1 : q11EdgeS005G021082E2AtanP2 = N3.frac (134438397326039158295721517904844006192321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_41157db541d0098e
  have hBridge2 : q11EdgeS005G021082E2AtanP1 = N3.frac (366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9657bbe44c30eb15
  have hBridge3 : q11EdgeS005G021082E2AtanDown = N3.frac (19148326833) (549755813888) := by simp only [q11EdgeS005G021082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19148326833 : Int) * (19148326833 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (366658420503387809889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G021082E2AtanDown * q11EdgeS005G021082E2AtanDown) = N3.frac (366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082E2AtanDown ^ 2) = (q11EdgeS005G021082E2AtanDown * q11EdgeS005G021082E2AtanDown) := pow_two q11EdgeS005G021082E2AtanDown
  have hBridge10 : (q11EdgeS005G021082E2AtanDown ^ 2) = N3.frac (366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (366658420503387809889 : Int) * (366658420503387809889 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (134438397326039158295721517904844006192321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082E2AtanP1 * (q11EdgeS005G021082E2AtanDown ^ 2)) = N3.frac (134438397326039158295721517904844006192321) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (134438397326039158295721517904844006192321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (134438397326039158295721517904844006192321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082E2AtanP1 * (q11EdgeS005G021082E2AtanDown ^ 2)) = q11EdgeS005G021082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082E2AtanDown ^ 2) 1 q11EdgeS005G021082E2AtanP1 q11EdgeS005G021082E2AtanP2 q11EdgeS005G021082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4b5a34dc259f3421 : q11EdgeS005G021082E2AtanP3 = N3.frac (49292970418572393033781190280528054354116758174161222319662369) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G021082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082E2AtanP3_exact : (q11EdgeS005G021082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G021082E2AtanP3 := by
  have hBridge1 : q11EdgeS005G021082E2AtanP3 = N3.frac (49292970418572393033781190280528054354116758174161222319662369) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4b5a34dc259f3421
  have hBridge2 : q11EdgeS005G021082E2AtanP2 = N3.frac (134438397326039158295721517904844006192321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_41157db541d0098e
  have hBridge3 : q11EdgeS005G021082E2AtanDown = N3.frac (19148326833) (549755813888) := by simp only [q11EdgeS005G021082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19148326833 : Int) * (19148326833 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (366658420503387809889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G021082E2AtanDown * q11EdgeS005G021082E2AtanDown) = N3.frac (366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082E2AtanDown ^ 2) = (q11EdgeS005G021082E2AtanDown * q11EdgeS005G021082E2AtanDown) := pow_two q11EdgeS005G021082E2AtanDown
  have hBridge10 : (q11EdgeS005G021082E2AtanDown ^ 2) = N3.frac (366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (134438397326039158295721517904844006192321 : Int) * (366658420503387809889 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (49292970418572393033781190280528054354116758174161222319662369 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082E2AtanP2 * (q11EdgeS005G021082E2AtanDown ^ 2)) = N3.frac (49292970418572393033781190280528054354116758174161222319662369) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49292970418572393033781190280528054354116758174161222319662369 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (49292970418572393033781190280528054354116758174161222319662369 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082E2AtanP2 * (q11EdgeS005G021082E2AtanDown ^ 2)) = q11EdgeS005G021082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082E2AtanDown ^ 2) 2 q11EdgeS005G021082E2AtanP2 q11EdgeS005G021082E2AtanP3 q11EdgeS005G021082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_efa0436bdf9d55ac : q11EdgeS005G021082E2AtanP4 = N3.frac (18073682675593972707313638393250606942913161851401223949279795284083044192839367041) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G021082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082E2AtanP4_exact : (q11EdgeS005G021082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G021082E2AtanP4 := by
  have hBridge1 : q11EdgeS005G021082E2AtanP4 = N3.frac (18073682675593972707313638393250606942913161851401223949279795284083044192839367041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_efa0436bdf9d55ac
  have hBridge2 : q11EdgeS005G021082E2AtanP3 = N3.frac (49292970418572393033781190280528054354116758174161222319662369) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4b5a34dc259f3421
  have hBridge3 : q11EdgeS005G021082E2AtanDown = N3.frac (19148326833) (549755813888) := by simp only [q11EdgeS005G021082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19148326833 : Int) * (19148326833 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (366658420503387809889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G021082E2AtanDown * q11EdgeS005G021082E2AtanDown) = N3.frac (366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082E2AtanDown ^ 2) = (q11EdgeS005G021082E2AtanDown * q11EdgeS005G021082E2AtanDown) := pow_two q11EdgeS005G021082E2AtanDown
  have hBridge10 : (q11EdgeS005G021082E2AtanDown ^ 2) = N3.frac (366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49292970418572393033781190280528054354116758174161222319662369 : Int) * (366658420503387809889 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (18073682675593972707313638393250606942913161851401223949279795284083044192839367041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082E2AtanP3 * (q11EdgeS005G021082E2AtanDown ^ 2)) = N3.frac (18073682675593972707313638393250606942913161851401223949279795284083044192839367041) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18073682675593972707313638393250606942913161851401223949279795284083044192839367041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (18073682675593972707313638393250606942913161851401223949279795284083044192839367041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082E2AtanP3 * (q11EdgeS005G021082E2AtanDown ^ 2)) = q11EdgeS005G021082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082E2AtanDown ^ 2) 3 q11EdgeS005G021082E2AtanP3 q11EdgeS005G021082E2AtanP4 q11EdgeS005G021082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ed2d6329e4e972ee : q11EdgeS005G021082E2AtanP5 = N3.frac (6626867942512730133082752691064058649128098070152081753198136466427311499469491830886543971150000468449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G021082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082E2AtanP5_exact : (q11EdgeS005G021082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G021082E2AtanP5 := by
  have hBridge1 : q11EdgeS005G021082E2AtanP5 = N3.frac (6626867942512730133082752691064058649128098070152081753198136466427311499469491830886543971150000468449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ed2d6329e4e972ee
  have hBridge2 : q11EdgeS005G021082E2AtanP4 = N3.frac (18073682675593972707313638393250606942913161851401223949279795284083044192839367041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_efa0436bdf9d55ac
  have hBridge3 : q11EdgeS005G021082E2AtanDown = N3.frac (19148326833) (549755813888) := by simp only [q11EdgeS005G021082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19148326833 : Int) * (19148326833 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (366658420503387809889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G021082E2AtanDown * q11EdgeS005G021082E2AtanDown) = N3.frac (366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082E2AtanDown ^ 2) = (q11EdgeS005G021082E2AtanDown * q11EdgeS005G021082E2AtanDown) := pow_two q11EdgeS005G021082E2AtanDown
  have hBridge10 : (q11EdgeS005G021082E2AtanDown ^ 2) = N3.frac (366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18073682675593972707313638393250606942913161851401223949279795284083044192839367041 : Int) * (366658420503387809889 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (6626867942512730133082752691064058649128098070152081753198136466427311499469491830886543971150000468449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082E2AtanP4 * (q11EdgeS005G021082E2AtanDown ^ 2)) = N3.frac (6626867942512730133082752691064058649128098070152081753198136466427311499469491830886543971150000468449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6626867942512730133082752691064058649128098070152081753198136466427311499469491830886543971150000468449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (6626867942512730133082752691064058649128098070152081753198136466427311499469491830886543971150000468449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082E2AtanP4 * (q11EdgeS005G021082E2AtanDown ^ 2)) = q11EdgeS005G021082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082E2AtanDown ^ 2) 4 q11EdgeS005G021082E2AtanP4 q11EdgeS005G021082E2AtanP5 q11EdgeS005G021082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f4c1c4fdf14691d5 : q11EdgeS005G021082E2AtanP6 = N3.frac (2429796932686253000487618608150918244230800320395052642284322578621110416554304425048099489844138889638265727093866154692161) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G021082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082E2AtanP6_exact : (q11EdgeS005G021082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G021082E2AtanP6 := by
  have hBridge1 : q11EdgeS005G021082E2AtanP6 = N3.frac (2429796932686253000487618608150918244230800320395052642284322578621110416554304425048099489844138889638265727093866154692161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f4c1c4fdf14691d5
  have hBridge2 : q11EdgeS005G021082E2AtanP5 = N3.frac (6626867942512730133082752691064058649128098070152081753198136466427311499469491830886543971150000468449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ed2d6329e4e972ee
  have hBridge3 : q11EdgeS005G021082E2AtanDown = N3.frac (19148326833) (549755813888) := by simp only [q11EdgeS005G021082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19148326833 : Int) * (19148326833 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (366658420503387809889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G021082E2AtanDown * q11EdgeS005G021082E2AtanDown) = N3.frac (366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082E2AtanDown ^ 2) = (q11EdgeS005G021082E2AtanDown * q11EdgeS005G021082E2AtanDown) := pow_two q11EdgeS005G021082E2AtanDown
  have hBridge10 : (q11EdgeS005G021082E2AtanDown ^ 2) = N3.frac (366658420503387809889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6626867942512730133082752691064058649128098070152081753198136466427311499469491830886543971150000468449 : Int) * (366658420503387809889 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2429796932686253000487618608150918244230800320395052642284322578621110416554304425048099489844138889638265727093866154692161 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082E2AtanP5 * (q11EdgeS005G021082E2AtanDown ^ 2)) = N3.frac (2429796932686253000487618608150918244230800320395052642284322578621110416554304425048099489844138889638265727093866154692161) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2429796932686253000487618608150918244230800320395052642284322578621110416554304425048099489844138889638265727093866154692161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2429796932686253000487618608150918244230800320395052642284322578621110416554304425048099489844138889638265727093866154692161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082E2AtanP5 * (q11EdgeS005G021082E2AtanDown ^ 2)) = q11EdgeS005G021082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082E2AtanDown ^ 2) 5 q11EdgeS005G021082E2AtanP5 q11EdgeS005G021082E2AtanP6 q11EdgeS005G021082E2AtanP5_exact hBridge19
def q11EdgeS005G021082E2AtanSeries : QI := ⟨((73012522310911475342532645852192971000212251255596558003382132996122417688499267815664663031117995730333377153376599199481367849944591839399143336465085583 : Rat) / (5005 * 2 ^ 507)), ((73012522312818744847880979324852652309152280491358385675338144754588571092346445190679618630857528222909802401359332589369744339821872818132427460806757233 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS005G021082E2AtanShifted : QI := ⟨((99688689850843344314849367769094950871381798882421572335212425902157271645142201184710536748888758288678276824509321215134472873697134172538057241150884660978685599979871 : Rat) / (477313995361328125 * 2 ^ 507)), ((19937737970205047141844183063701006654465593157434049360704596106465297988059006512673614894391937433481368472963280881003074089342026189492364657679472503870192464919277 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS005G021082E2AtanPositive : QI := ⟨((42891507305566700172535614646437335513854265821330942387037868972399223372034042675175251066165482682313653298949298042635785544609069989454856945995155708324590845986067 : Rat) / (95462799072265625 * 2 ^ 507)), ((214457536528015392258049579277233978601773649236050733434557290449223778714366249911840992129277089613733768485986871151261741058635155691643920672791846023544541823723169 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G021082E2AtanValue : QI := ⟨((-1179041710759 : Rat) / 1099511627776), ((-1179041710757 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5c34783819ce30e7 : q11EdgeS005G021082E2AtanSeries.lo = N3.frac (73012522310911475342532645852192971000212251255596558003382132996122417688499267815664663031117995730333377153376599199481367849944591839399143336465085583) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G021082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_912922d6745a0487 : q11EdgeS005G021082E2AtanSeries.hi = N3.frac (73012522312818744847880979324852652309152280491358385675338144754588571092346445190679618630857528222909802401359332589369744339821872818132427460806757233) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G021082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082E2AtanSeries_exact : atser q11EdgeS005G021082E2AtanRatio = q11EdgeS005G021082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G021082E2AtanRatio q11EdgeS005G021082E2AtanDown q11EdgeS005G021082E2AtanUp q11EdgeS005G021082E2AtanH0 q11EdgeS005G021082E2AtanP6 q11EdgeS005G021082E2AtanSeries
    q11EdgeS005G021082E2AtanDown_exact q11EdgeS005G021082E2AtanUp_exact q11EdgeS005G021082E2AtanH0_exact q11EdgeS005G021082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082E2AtanDown = N3.frac (19148326833) (549755813888) := by simp only [q11EdgeS005G021082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G021082E2AtanUp = N3.frac (38296653667) (1099511627776) := by simp only [q11EdgeS005G021082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G021082E2AtanH0 = N3.frac (970473109633596938263324419249635170990308932590520570263119880444558186995023345970323434819715440822340246930158628413) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cee6e0e850ffec90
  have hBridge7 : q11EdgeS005G021082E2AtanP6 = N3.frac (2429796932686253000487618608150918244230800320395052642284322578621110416554304425048099489844138889638265727093866154692161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f4c1c4fdf14691d5
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (19148326833 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G021082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (19148326833 : Int) * (970473109633596938263324419249635170990308932590520570263119880444558186995023345970323434819715440822340246930158628413 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (18582936285901955051254259396901930870134275716882653237007760277012285500866637173104986648647083692922841336148602341387124106029 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G021082E2AtanDown * q11EdgeS005G021082E2AtanH0) = N3.frac (18582936285901955051254259396901930870134275716882653237007760277012285500866637173104986648647083692922841336148602341387124106029) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (19148326833 : Int) * (2429796932686253000487618608150918244230800320395052642284322578621110416554304425048099489844138889638265727093866154692161 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (46526545804897273099463829478726340329593881220085583670700444447438360729562594823799160777036135688239229285695732399602435331056113 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G021082E2AtanDown * q11EdgeS005G021082E2AtanP6) = N3.frac (46526545804897273099463829478726340329593881220085583670700444447438360729562594823799160777036135688239229285695732399602435331056113) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (46526545804897273099463829478726340329593881220085583670700444447438360729562594823799160777036135688239229285695732399602435331056113 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (46526545804897273099463829478726340329593881220085583670700444447438360729562594823799160777036135688239229285695732399602435331056113 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G021082E2AtanDown * q11EdgeS005G021082E2AtanP6) / (13 : Rat)) = N3.frac (46526545804897273099463829478726340329593881220085583670700444447438360729562594823799160777036135688239229285695732399602435331056113) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((18582936285901955051254259396901930870134275716882653237007760277012285500866637173104986648647083692922841336148602341387124106029 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (46526545804897273099463829478726340329593881220085583670700444447438360729562594823799160777036135688239229285695732399602435331056113 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (73012522310911475342532645852192971000212251255596558003382132996122417688499267815664663031117995730333377153376599199481367849944591839399143336465085583 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G021082E2AtanDown * q11EdgeS005G021082E2AtanH0) - ((q11EdgeS005G021082E2AtanDown * q11EdgeS005G021082E2AtanP6) / (13 : Rat))) = N3.frac (73012522310911475342532645852192971000212251255596558003382132996122417688499267815664663031117995730333377153376599199481367849944591839399143336465085583) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((18582936285901955051254259396901930870134275716882653237007760277012285500866637173104986648647083692922841336148602341387124106029 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (46526545804897273099463829478726340329593881220085583670700444447438360729562594823799160777036135688239229285695732399602435331056113 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (73012522310911475378358086121963871286799399954215840057169421535588317114938610040192200792881193744658730951694423679425574399930305787093018541378292593 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G021082E2AtanDown * q11EdgeS005G021082E2AtanH0) + ((q11EdgeS005G021082E2AtanDown * q11EdgeS005G021082E2AtanP6) / (13 : Rat))) = N3.frac (73012522310911475378358086121963871286799399954215840057169421535588317114938610040192200792881193744658730951694423679425574399930305787093018541378292593) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((38296653667 : Int) * 549755813888 - (19148326833 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G021082E2AtanUp - q11EdgeS005G021082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((73012522310911475378358086121963871286799399954215840057169421535588317114938610040192200792881193744658730951694423679425574399930305787093018541378292593 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (73012522312818744847880979324852652309152280491358385675338144754588571092346445190679618630857528222909802401359332589369744339821872818132427460806757233 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G021082E2AtanDown * q11EdgeS005G021082E2AtanH0) + ((q11EdgeS005G021082E2AtanDown * q11EdgeS005G021082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G021082E2AtanUp - q11EdgeS005G021082E2AtanDown)) = N3.frac (73012522312818744847880979324852652309152280491358385675338144754588571092346445190679618630857528222909802401359332589369744339821872818132427460806757233) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G021082E2AtanSeries.lo = N3.frac (73012522310911475342532645852192971000212251255596558003382132996122417688499267815664663031117995730333377153376599199481367849944591839399143336465085583) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5c34783819ce30e7
  have hBridge52 : q11EdgeS005G021082E2AtanSeries.hi = N3.frac (73012522312818744847880979324852652309152280491358385675338144754588571092346445190679618630857528222909802401359332589369744339821872818132427460806757233) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_912922d6745a0487
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (73012522310911475342532645852192971000212251255596558003382132996122417688499267815664663031117995730333377153376599199481367849944591839399143336465085583 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (73012522310911475342532645852192971000212251255596558003382132996122417688499267815664663031117995730333377153376599199481367849944591839399143336465085583 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G021082E2AtanDown * q11EdgeS005G021082E2AtanH0) - ((q11EdgeS005G021082E2AtanDown * q11EdgeS005G021082E2AtanP6) / (13 : Rat))) = q11EdgeS005G021082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (73012522312818744847880979324852652309152280491358385675338144754588571092346445190679618630857528222909802401359332589369744339821872818132427460806757233 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (73012522312818744847880979324852652309152280491358385675338144754588571092346445190679618630857528222909802401359332589369744339821872818132427460806757233 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G021082E2AtanDown * q11EdgeS005G021082E2AtanH0) + ((q11EdgeS005G021082E2AtanDown * q11EdgeS005G021082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G021082E2AtanUp - q11EdgeS005G021082E2AtanDown)) = q11EdgeS005G021082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_936f09859fa4c9ba : q11EdgeS005G021082E2AtanShifted.lo = N3.frac (99688689850843344314849367769094950871381798882421572335212425902157271645142201184710536748888758288678276824509321215134472873697134172538057241150884660978685599979871) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G021082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_48f2598e96038a34 : q11EdgeS005G021082E2AtanShifted.hi = N3.frac (19937737970205047141844183063701006654465593157434049360704596106465297988059006512673614894391937433481368472963280881003074089342026189492364657679472503870192464919277) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G021082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082E2AtanShifted_exact : atanS q11EdgeS005G021082E2AtanReduced = q11EdgeS005G021082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G021082E2AtanReduced q11EdgeS005G021082E2AtanRatio q11EdgeS005G021082E2AtanIndex q11EdgeS005G021082E2AtanSeries q11EdgeS005G021082E2AtanShifted
    q11EdgeS005G021082E2AtanIndex_exact q11EdgeS005G021082E2AtanRatio_exact q11EdgeS005G021082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G021082E2AtanSeries.lo = N3.frac (73012522310911475342532645852192971000212251255596558003382132996122417688499267815664663031117995730333377153376599199481367849944591839399143336465085583) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5c34783819ce30e7
  have hBridge9 : q11EdgeS005G021082E2AtanSeries.hi = N3.frac (73012522312818744847880979324852652309152280491358385675338144754588571092346445190679618630857528222909802401359332589369744339821872818132427460806757233) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_912922d6745a0487
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (73012522310911475342532645852192971000212251255596558003382132996122417688499267815664663031117995730333377153376599199481367849944591839399143336465085583 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (99688689850843344314849367769094950871381798882421572335212425902157271645142201184710536748888758288678276824509321215134472873697134172538057241150884660978685599979871 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G021082E2AtanSeries.lo) = N3.frac (99688689850843344314849367769094950871381798882421572335212425902157271645142201184710536748888758288678276824509321215134472873697134172538057241150884660978685599979871) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (73012522312818744847880979324852652309152280491358385675338144754588571092346445190679618630857528222909802401359332589369744339821872818132427460806757233 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (19937737970205047141844183063701006654465593157434049360704596106465297988059006512673614894391937433481368472963280881003074089342026189492364657679472503870192464919277 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G021082E2AtanSeries.hi) = N3.frac (19937737970205047141844183063701006654465593157434049360704596106465297988059006512673614894391937433481368472963280881003074089342026189492364657679472503870192464919277) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G021082E2AtanShifted.lo = N3.frac (99688689850843344314849367769094950871381798882421572335212425902157271645142201184710536748888758288678276824509321215134472873697134172538057241150884660978685599979871) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_936f09859fa4c9ba
  have hBridge21 : q11EdgeS005G021082E2AtanShifted.hi = N3.frac (19937737970205047141844183063701006654465593157434049360704596106465297988059006512673614894391937433481368472963280881003074089342026189492364657679472503870192464919277) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_48f2598e96038a34
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (99688689850843344314849367769094950871381798882421572335212425902157271645142201184710536748888758288678276824509321215134472873697134172538057241150884660978685599979871 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (99688689850843344314849367769094950871381798882421572335212425902157271645142201184710536748888758288678276824509321215134472873697134172538057241150884660978685599979871 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G021082E2AtanSeries.lo) = q11EdgeS005G021082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (19937737970205047141844183063701006654465593157434049360704596106465297988059006512673614894391937433481368472963280881003074089342026189492364657679472503870192464919277 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (19937737970205047141844183063701006654465593157434049360704596106465297988059006512673614894391937433481368472963280881003074089342026189492364657679472503870192464919277 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G021082E2AtanSeries.hi) = q11EdgeS005G021082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G021082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e3b47a045b4ea0e7 : q11EdgeS005G021082E2AtanPositive.lo = N3.frac (42891507305566700172535614646437335513854265821330942387037868972399223372034042675175251066165482682313653298949298042635785544609069989454856945995155708324590845986067) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G021082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_90ff56ab807394bf : q11EdgeS005G021082E2AtanPositive.hi = N3.frac (214457536528015392258049579277233978601773649236050733434557290449223778714366249911840992129277089613733768485986871151261741058635155691643920672791846023544541823723169) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G021082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082E2AtanPositive_exact : atanP q11EdgeS005G021082E2AtanMagnitude = q11EdgeS005G021082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G021082E2AtanMagnitude q11EdgeS005G021082E2AtanReduced q11EdgeS005G021082E2AtanShifted q11EdgeS005G021082E2AtanPositive
    q11EdgeS005G021082E2AtanReduced_exact q11EdgeS005G021082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082E2AtanMagnitude = N3.frac (43099966150796798150839) (23459739352850000000000) := by simp only [q11EdgeS005G021082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 23459739352850000000000 < (43099966150796798150839 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G021082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G021082E2AtanShifted.lo = N3.frac (99688689850843344314849367769094950871381798882421572335212425902157271645142201184710536748888758288678276824509321215134472873697134172538057241150884660978685599979871) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_936f09859fa4c9ba
  have hBridge24 : q11EdgeS005G021082E2AtanShifted.hi = N3.frac (19937737970205047141844183063701006654465593157434049360704596106465297988059006512673614894391937433481368472963280881003074089342026189492364657679472503870192464919277) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_48f2598e96038a34
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) - (19937737970205047141844183063701006654465593157434049360704596106465297988059006512673614894391937433481368472963280881003074089342026189492364657679472503870192464919277 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (42891507305566700172535614646437335513854265821330942387037868972399223372034042675175251066165482682313653298949298042635785544609069989454856945995155708324590845986067 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G021082E2AtanShifted.hi) = N3.frac (42891507305566700172535614646437335513854265821330942387037868972399223372034042675175251066165482682313653298949298042635785544609069989454856945995155708324590845986067) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (99688689850843344314849367769094950871381798882421572335212425902157271645142201184710536748888758288678276824509321215134472873697134172538057241150884660978685599979871 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (214457536528015392258049579277233978601773649236050733434557290449223778714366249911840992129277089613733768485986871151261741058635155691643920672791846023544541823723169 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G021082E2AtanShifted.lo) = N3.frac (214457536528015392258049579277233978601773649236050733434557290449223778714366249911840992129277089613733768485986871151261741058635155691643920672791846023544541823723169) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G021082E2AtanPositive.lo = N3.frac (42891507305566700172535614646437335513854265821330942387037868972399223372034042675175251066165482682313653298949298042635785544609069989454856945995155708324590845986067) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e3b47a045b4ea0e7
  have hBridge46 : q11EdgeS005G021082E2AtanPositive.hi = N3.frac (214457536528015392258049579277233978601773649236050733434557290449223778714366249911840992129277089613733768485986871151261741058635155691643920672791846023544541823723169) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_90ff56ab807394bf
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (42891507305566700172535614646437335513854265821330942387037868972399223372034042675175251066165482682313653298949298042635785544609069989454856945995155708324590845986067 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (42891507305566700172535614646437335513854265821330942387037868972399223372034042675175251066165482682313653298949298042635785544609069989454856945995155708324590845986067 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G021082E2AtanShifted.hi) = q11EdgeS005G021082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (214457536528015392258049579277233978601773649236050733434557290449223778714366249911840992129277089613733768485986871151261741058635155691643920672791846023544541823723169 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (214457536528015392258049579277233978601773649236050733434557290449223778714366249911840992129277089613733768485986871151261741058635155691643920672791846023544541823723169 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G021082E2AtanShifted.lo) = q11EdgeS005G021082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G021082E2AtanValue_exact : atanI q11EdgeS005G021082E2AtanArgument = q11EdgeS005G021082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G021082E2AtanArgument q11EdgeS005G021082E2AtanMagnitude q11EdgeS005G021082E2AtanPositive q11EdgeS005G021082E2AtanValue
    q11EdgeS005G021082E2AtanMagnitude_exact q11EdgeS005G021082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082E2AtanArgument = N3.frac (-43099966150796798150839) (23459739352850000000000) := by simp only [q11EdgeS005G021082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-43099966150796798150839 : Int) * 1 < (0 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G021082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082E2AtanPositive.lo = N3.frac (42891507305566700172535614646437335513854265821330942387037868972399223372034042675175251066165482682313653298949298042635785544609069989454856945995155708324590845986067) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e3b47a045b4ea0e7
  have hBridge10 : q11EdgeS005G021082E2AtanPositive.hi = N3.frac (214457536528015392258049579277233978601773649236050733434557290449223778714366249911840992129277089613733768485986871151261741058635155691643920672791846023544541823723169) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_90ff56ab807394bf
  have hBridge11 : (-q11EdgeS005G021082E2AtanPositive.hi) = N3.frac (-214457536528015392258049579277233978601773649236050733434557290449223778714366249911840992129277089613733768485986871151261741058635155691643920672791846023544541823723169) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (214457536528015392258049579277233978601773649236050733434557290449223778714366249911840992129277089613733768485986871151261741058635155691643920672791846023544541823723169) (((477313995361328125 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-1179041710759 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (-214457536528015392258049579277233978601773649236050733434557290449223778714366249911840992129277089613733768485986871151261741058635155691643920672791846023544541823723169 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 71275268063918922245008202480250192022919259680293181464286298309792022290463998727990820161596500827627749629868356249371401612257817516335106637963998158026800004857856 rfl
  have hInt14 : (-214457536528015392258049579277233978601773649236050733434557290449223778714366249911840992129277089613733768485986871151261741058635155691643920672791846023544541823723169 : Int) * 1099511627776 < ((-1179041710759 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 128716431063524804066222442449219214188558931731395530344354733151647792785285465959396470025063048812755402885493437639802577501660107193527067197300001841973199995142143 rfl
  have hBridge15 : (rdn (-q11EdgeS005G021082E2AtanPositive.hi)) = N3.frac (-1179041710759) 1099511627776 := root129_rdn_cert (-1179041710759 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G021082E2AtanPositive.lo) = N3.frac (-42891507305566700172535614646437335513854265821330942387037868972399223372034042675175251066165482682313653298949298042635785544609069989454856945995155708324590845986067) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (42891507305566700172535614646437335513854265821330942387037868972399223372034042675175251066165482682313653298949298042635785544609069989454856945995155708324590845986067) (((95462799072265625 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((-1179041710757 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (-42891507305566700172535614646437335513854265821330942387037868972399223372034042675175251066165482682313653298949298042635785544609069989454856945995155708324590845986067 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14255054627969559954471899742578454756062322955389295485065589449987742936174131567882768847611540345625027129652504332820977904366731064136748643473245160670557013803007 rfl
  have hInt19 : (-42891507305566700172535614646437335513854265821330942387037868972399223372034042675175251066165482682313653298949298042635785544609069989454856945995155708324590845986067 : Int) * 1099511627776 ≤ (-1179041710757 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25743285197519185307774229243315426486233315326948446876662616842300220078975761369594689189720369582451603373419854445013817918416853877835686123579554839329442986196992 rfl
  have hBridge20 : (rup (-q11EdgeS005G021082E2AtanPositive.lo)) = N3.frac (-1179041710757) 1099511627776 := root129_rup_cert (-1179041710757 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G021082E2AtanValue.lo = N3.frac (-1179041710759) (1099511627776) := by simp only [q11EdgeS005G021082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G021082E2AtanValue.hi = N3.frac (-1179041710757) (1099511627776) := by simp only [q11EdgeS005G021082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1179041710759 : Int) * 1099511627776 = (-1179041710759 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G021082E2AtanPositive.hi)) = q11EdgeS005G021082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1179041710757 : Int) * 1099511627776 = (-1179041710757 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G021082E2AtanPositive.lo)) = q11EdgeS005G021082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G021082E2 : EV := ⟨⟨((-199888690599 : Rat) / 549755813888), ((-199888690597 : Rat) / 549755813888)⟩, ⟨((698816808379 : Rat) / 1099511627776), ((174704202095 : Rat) / 274877906944)⟩, ⟨((-1179041710759 : Rat) / 1099511627776), ((-1179041710757 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G021082E2AtU_exact : edge q11EdgeS005G021082E2U q11EdgeS005G021082Y = q11EdgeS005G021082E2 := by
  refine q11Edge082_exact q11EdgeS005G021082E2U q11EdgeS005G021082Y q11EdgeS005G021082E2LogArgument q11EdgeS005G021082E2AtanArgument q11EdgeS005G021082E2LogValue q11EdgeS005G021082E2AtanValue q11EdgeS005G021082E2
    q11EdgeS005G021082E2LogArgument_exact q11EdgeS005G021082E2AtanArgument_exact q11EdgeS005G021082E2LogValue_exact q11EdgeS005G021082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082E2U = N3.frac (-43099966150796798150839) (25989659636683470445000) := by simp only [q11EdgeS005G021082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-43099966150796798150839 : Int) * 1 < (0 : Int) * 25989659636683470445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G021082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (5197931927336694089 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 5197931927336694089 ≤ (4691947870570000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G021082E2LogValue.lo = N3.frac (698816808379) (549755813888) := by simp only [q11EdgeS005G021082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G021082E2LogValue.hi = N3.frac (174704202095) (137438953472) := by simp only [q11EdgeS005G021082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (698816808379 : Int) * (1099511627776 : Int) = (698816808379 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082E2LogValue.lo) = N3.frac (698816808379) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (174704202095 : Int) * (274877906944 : Int) = (174704202095 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082E2LogValue.hi) = N3.frac (174704202095) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G021082E2AtanValue.lo = N3.frac (-1179041710759) (1099511627776) := by simp only [q11EdgeS005G021082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G021082E2AtanValue.hi = N3.frac (-1179041710757) (1099511627776) := by simp only [q11EdgeS005G021082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((174704202095 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-100173704849 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082E2LogValue.hi) - (1 : Rat)) = N3.frac (-100173704849) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (7143983243118511837763684270080000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-43099966150796798150839 : Int) * (-100173704849 : Int) * (7143983243118511837763684270080000 : Int) = (4317483288191809084136374967718311 : Int) * 25989659636683470445000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082E2LogValue.hi) - (1 : Rat))) = N3.frac (4317483288191809084136374967718311) (7143983243118511837763684270080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (4691947870570000000 : Int) * (-1179041710759 : Int) * (44649895269490698986023026688 : Int) = (-43218767532100780534864296875 : Int) * 5197931927336694089 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G021082Y * q11EdgeS005G021082E2AtanValue.lo) = N3.frac (-43218767532100780534864296875) (44649895269490698986023026688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (7143983243118511837763684270080000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (7143983243118511837763684270080000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((4317483288191809084136374967718311 : Int) * 44649895269490698986023026688 + (-43218767532100780534864296875 : Int) * 7143983243118511837763684270080000) * (7143983243118511837763684270080000 : Int) = (-2597519516944315801441912532281689 : Int) * 7143983243118511837763684270080000 * 44649895269490698986023026688 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082E2AtanValue.lo)) = N3.frac (-2597519516944315801441912532281689) (7143983243118511837763684270080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((698816808379 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-400694819397 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082E2LogValue.lo) - (1 : Rat)) = N3.frac (-400694819397) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (28575932972474047351054737080320000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-43099966150796798150839 : Int) * (-400694819397 : Int) * (28575932972474047351054737080320000 : Int) = (17269933152810336302696296669024083 : Int) * 25989659636683470445000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082E2LogValue.lo) - (1 : Rat))) = N3.frac (17269933152810336302696296669024083) (28575932972474047351054737080320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (4691947870570000000 : Int) * (-1179041710757 : Int) * (44649895269490698986023026688 : Int) = (-43218767532027468849386640625 : Int) * 5197931927336694089 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G021082Y * q11EdgeS005G021082E2AtanValue.hi) = N3.frac (-43218767532027468849386640625) (44649895269490698986023026688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (28575932972474047351054737080320000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (28575932972474047351054737080320000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((17269933152810336302696296669024083 : Int) * 44649895269490698986023026688 + (-43218767532027468849386640625 : Int) * 28575932972474047351054737080320000) * (28575932972474047351054737080320000 : Int) = (-10390078067687243760911153330975917 : Int) * 28575932972474047351054737080320000 * 44649895269490698986023026688 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082E2AtanValue.hi)) = N3.frac (-10390078067687243760911153330975917) (28575932972474047351054737080320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (7143983243118511837763684270080000 : Nat) := by decide +kernel
  have hInt79 : (-399777381198 : Int) * 7143983243118511837763684270080000 ≤ (-2597519516944315801441912532281689 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-2597519516944315801441912532281689 : Int) * 1099511627776 < ((-399777381198 : Int)+1) * 7143983243118511837763684270080000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082E2AtanValue.lo))) = N3.frac (-399777381198) 1099511627776 := root129_rdn_cert (-399777381198 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (28575932972474047351054737080320000 : Nat) := by decide +kernel
  have hInt83 : ((-399777381194 : Int)-1) * 28575932972474047351054737080320000 < (-10390078067687243760911153330975917 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-10390078067687243760911153330975917 : Int) * 1099511627776 ≤ (-399777381194 : Int) * 28575932972474047351054737080320000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082E2AtanValue.hi))) = N3.frac (-399777381194) 1099511627776 := root129_rup_cert (-399777381194 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G021082E2.g.lo = N3.frac (-199888690599) (549755813888) := by simp only [q11EdgeS005G021082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-399777381198 : Int) * 549755813888 = (-199888690599 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082E2AtanValue.lo))) = q11EdgeS005G021082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G021082E2.g.hi = N3.frac (-199888690597) (549755813888) := by simp only [q11EdgeS005G021082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-399777381194 : Int) * 549755813888 = (-199888690597 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082E2AtanValue.hi))) = q11EdgeS005G021082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G021082E2.l.lo = N3.frac (698816808379) (1099511627776) := by simp only [q11EdgeS005G021082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (698816808379 : Int) * 1099511627776 = (698816808379 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082E2LogValue.lo) = q11EdgeS005G021082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G021082E2.l.hi = N3.frac (174704202095) (274877906944) := by simp only [q11EdgeS005G021082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (174704202095 : Int) * 274877906944 = (174704202095 : Int) * 274877906944 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082E2LogValue.hi) = q11EdgeS005G021082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G021082E2.a.lo = N3.frac (-1179041710759) (1099511627776) := by simp only [q11EdgeS005G021082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1179041710759 : Int) * 1099511627776 = (-1179041710759 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G021082E2AtanValue.lo = q11EdgeS005G021082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G021082E2.a.hi = N3.frac (-1179041710757) (1099511627776) := by simp only [q11EdgeS005G021082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1179041710757 : Int) * 1099511627776 = (-1179041710757 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G021082E2AtanValue.hi = q11EdgeS005G021082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G021082E2_exact : edge (q11EdgeS005G021082X - 2) q11EdgeS005G021082Y = q11EdgeS005G021082E2 := by
  rw [q11EdgeS005G021082E2U_exact]
  exact q11EdgeS005G021082E2AtU_exact

end Li2Lean.P0.Q11Data
end
