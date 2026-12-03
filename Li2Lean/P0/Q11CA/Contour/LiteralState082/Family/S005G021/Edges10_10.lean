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

def q11EdgeS005G021082F01U : Rat := ((47863842577595348406661 : Rat) / 25989659636683470445000)
def q11EdgeS005G021082F01LogArgument : Rat := ((2841306796796488262562256704136107791429168921 : Rat) / 675462408030653980970098047889188498025000000)
def q11EdgeS005G021082F01AtanArgument : Rat := ((47863842577595348406661 : Rat) / 23459739352850000000000)
theorem q11EdgeS005G021082F01U_exact : q11EdgeS005G021082X + frequencyEdge 1 = q11EdgeS005G021082F01U := by
  have hBridge1 : q11EdgeS005G021082X = N3.frac (8879353122570142739161) (25989659636683470445000) := by simp only [q11EdgeS005G021082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((8879353122570142739161 : Int) * 2 + (3 : Int) * 25989659636683470445000) * (25989659636683470445000 : Int) = (47863842577595348406661 : Int) * 25989659636683470445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G021082X + frequencyEdge 1) = N3.frac (47863842577595348406661) (25989659636683470445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G021082F01U = N3.frac (47863842577595348406661) (25989659636683470445000) := by simp only [q11EdgeS005G021082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (47863842577595348406661 : Int) * 25989659636683470445000 = (47863842577595348406661 : Int) * 25989659636683470445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G021082X + frequencyEdge 1) = q11EdgeS005G021082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G021082F01LogArgument_exact : q11EdgeS005G021082F01U ^ 2 + q11EdgeS005G021082Y ^ 2 = q11EdgeS005G021082F01LogArgument := by
  have hBridge1 : q11EdgeS005G021082F01U = N3.frac (47863842577595348406661) (25989659636683470445000) := by simp only [q11EdgeS005G021082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (47863842577595348406661 : Int) * (47863842577595348406661 : Int) * (675462408030653980970098047889188498025000000 : Int) = (2290947426292829325759134204136107791429168921 : Int) * 25989659636683470445000 * 25989659636683470445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082F01U * q11EdgeS005G021082F01U) = N3.frac (2290947426292829325759134204136107791429168921) (675462408030653980970098047889188498025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F01U ^ 2) = (q11EdgeS005G021082F01U * q11EdgeS005G021082F01U) := pow_two q11EdgeS005G021082F01U
  have hBridge8 : (q11EdgeS005G021082F01U ^ 2) = N3.frac (2290947426292829325759134204136107791429168921) (675462408030653980970098047889188498025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2290947426292829325759134204136107791429168921 : Int) * 27018496321226159238803921915567539921 + (22014374820146357472124900000000000000 : Int) * 675462408030653980970098047889188498025000000) * (675462408030653980970098047889188498025000000 : Int) = (2841306796796488262562256704136107791429168921 : Int) * 675462408030653980970098047889188498025000000 * 27018496321226159238803921915567539921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G021082F01U ^ 2) + (q11EdgeS005G021082Y ^ 2)) = N3.frac (2841306796796488262562256704136107791429168921) (675462408030653980970098047889188498025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G021082F01LogArgument = N3.frac (2841306796796488262562256704136107791429168921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2841306796796488262562256704136107791429168921 : Int) * 675462408030653980970098047889188498025000000 = (2841306796796488262562256704136107791429168921 : Int) * 675462408030653980970098047889188498025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G021082F01U ^ 2) + (q11EdgeS005G021082Y ^ 2)) = q11EdgeS005G021082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G021082F01AtanArgument_exact : q11EdgeS005G021082F01U / q11EdgeS005G021082Y = q11EdgeS005G021082F01AtanArgument := by
  have hBridge1 : q11EdgeS005G021082F01U = N3.frac (47863842577595348406661) (25989659636683470445000) := by simp only [q11EdgeS005G021082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082Y = N3.frac (4691947870570000000) (5197931927336694089) := by simp only [q11EdgeS005G021082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4691947870570000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (47863842577595348406661 : Int) * 5197931927336694089 * (23459739352850000000000 : Int) = (47863842577595348406661 : Int) * 25989659636683470445000 * (4691947870570000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082F01U / q11EdgeS005G021082Y) = N3.frac (47863842577595348406661) (23459739352850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G021082F01AtanArgument = N3.frac (47863842577595348406661) (23459739352850000000000) := by simp only [q11EdgeS005G021082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (47863842577595348406661 : Int) * 23459739352850000000000 = (47863842577595348406661 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G021082F01U / q11EdgeS005G021082Y) = q11EdgeS005G021082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G021082F01LogK : Int := 2
def q11EdgeS005G021082F01LogDown : Rat := ((1156263407117 : Rat) / 1099511627776)
def q11EdgeS005G021082F01LogUp : Rat := ((578131703559 : Rat) / 549755813888)
def q11EdgeS005G021082F01LogY : Rat := ((56751779341 : Rat) / 2255775034893)
theorem q11EdgeS005G021082F01LogK_exact : logRed q11EdgeS005G021082F01LogArgument = q11EdgeS005G021082F01LogK := by
  have hBridge1 : q11EdgeS005G021082F01LogArgument = N3.frac (2841306796796488262562256704136107791429168921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (675462408030653980970098047889188498025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (136622502620553462315722064238452117280269481 : Int) * 2841306796796488262562256704136107791429168921 + (-574697334264541070285634120300574168026739150 : Int) * 675462408030653980970098047889188498025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G021082F01LogArgument.num = (2841306796796488262562256704136107791429168921 : Int) ∧ q11EdgeS005G021082F01LogArgument.den = (675462408030653980970098047889188498025000000 : Nat) := N3.canonical hInt2 (136622502620553462315722064238452117280269481) (-574697334264541070285634120300574168026739150) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 150 ≤ 2841306796796488262562256704136107791429168921 := by decide +kernel
  have hInt6 : (2841306796796488262562256704136107791429168921 : Nat) < 2 ^ (150 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 2841306796796488262562256704136107791429168921 = 150 := N3.log2 hInt5 hInt6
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
  have hInt21 : (2841306796796488262562256704136107791429168921 : Int) * 1 * (2701849632122615923880392191556753992100000000 : Int) = (2841306796796488262562256704136107791429168921 : Int) * 675462408030653980970098047889188498025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082F01LogArgument / pow2z (2 : Int)) = N3.frac (2841306796796488262562256704136107791429168921) (2701849632122615923880392191556753992100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (2841306796796488262562256704136107791429168921 : Int) * 3 ≤ (4 : Int) * 2701849632122615923880392191556753992100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G021082F01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (2701849632122615923880392191556753992100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 2701849632122615923880392191556753992100000000 ≤ (2841306796796488262562256704136107791429168921 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G021082F01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (150 : Int) - 148 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G021082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G021082F01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2841306796796488262562256704136107791429168921 : Int) - (Nat.log2 675462408030653980970098047889188498025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G021082F01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G021082F01LogDown_exact : rdn (q11EdgeS005G021082F01LogArgument / pow2z q11EdgeS005G021082F01LogK) = q11EdgeS005G021082F01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G021082F01LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G021082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G021082F01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F01LogArgument = N3.frac (2841306796796488262562256704136107791429168921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2701849632122615923880392191556753992100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2841306796796488262562256704136107791429168921 : Int) * 1 * (2701849632122615923880392191556753992100000000 : Int) = (2841306796796488262562256704136107791429168921 : Int) * 675462408030653980970098047889188498025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082F01LogArgument / pow2z q11EdgeS005G021082F01LogK) = N3.frac (2841306796796488262562256704136107791429168921) (2701849632122615923880392191556753992100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2701849632122615923880392191556753992100000000 : Nat) := by decide +kernel
  have hInt17 : (1156263407117 : Int) * 2701849632122615923880392191556753992100000000 ≤ (2841306796796488262562256704136107791429168921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2841306796796488262562256704136107791429168921 : Int) * 1099511627776 < ((1156263407117 : Int)+1) * 2701849632122615923880392191556753992100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G021082F01LogArgument / pow2z q11EdgeS005G021082F01LogK)) = N3.frac (1156263407117) 1099511627776 := root129_rdn_cert (1156263407117 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G021082F01LogDown = N3.frac (1156263407117) (1099511627776) := by simp only [q11EdgeS005G021082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1156263407117 : Int) * 1099511627776 = (1156263407117 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G021082F01LogArgument / pow2z q11EdgeS005G021082F01LogK)) = q11EdgeS005G021082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G021082F01LogUp_exact : rup (q11EdgeS005G021082F01LogArgument / pow2z q11EdgeS005G021082F01LogK) = q11EdgeS005G021082F01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G021082F01LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G021082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G021082F01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F01LogArgument = N3.frac (2841306796796488262562256704136107791429168921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2701849632122615923880392191556753992100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2841306796796488262562256704136107791429168921 : Int) * 1 * (2701849632122615923880392191556753992100000000 : Int) = (2841306796796488262562256704136107791429168921 : Int) * 675462408030653980970098047889188498025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082F01LogArgument / pow2z q11EdgeS005G021082F01LogK) = N3.frac (2841306796796488262562256704136107791429168921) (2701849632122615923880392191556753992100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2701849632122615923880392191556753992100000000 : Nat) := by decide +kernel
  have hInt17 : ((1156263407118 : Int)-1) * 2701849632122615923880392191556753992100000000 < (2841306796796488262562256704136107791429168921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2841306796796488262562256704136107791429168921 : Int) * 1099511627776 ≤ (1156263407118 : Int) * 2701849632122615923880392191556753992100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G021082F01LogArgument / pow2z q11EdgeS005G021082F01LogK)) = N3.frac (1156263407118) 1099511627776 := root129_rup_cert (1156263407118 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G021082F01LogUp = N3.frac (578131703559) (549755813888) := by simp only [q11EdgeS005G021082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1156263407118 : Int) * 549755813888 = (578131703559 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G021082F01LogArgument / pow2z q11EdgeS005G021082F01LogK)) = q11EdgeS005G021082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G021082F01LogY_exact : logCoordinate q11EdgeS005G021082F01LogDown = q11EdgeS005G021082F01LogY := by
  have hBridge1 : q11EdgeS005G021082F01LogDown = N3.frac (1156263407117) (1099511627776) := by simp only [q11EdgeS005G021082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1156263407117 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (56751779341 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G021082F01LogDown - (1 : Rat)) = N3.frac (56751779341) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1156263407117 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2255775034893 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G021082F01LogDown + (1 : Rat)) = N3.frac (2255775034893) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2255775034893 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2255775034893 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (56751779341 : Int) * 1099511627776 * (2255775034893 : Int) = (56751779341 : Int) * 1099511627776 * (2255775034893 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G021082F01LogDown - (1 : Rat)) / (q11EdgeS005G021082F01LogDown + (1 : Rat))) = N3.frac (56751779341) (2255775034893) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G021082F01LogDown = ((q11EdgeS005G021082F01LogDown - (1 : Rat)) / (q11EdgeS005G021082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G021082F01LogDown = N3.frac (56751779341) (2255775034893) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G021082F01LogY = N3.frac (56751779341) (2255775034893) := by simp only [q11EdgeS005G021082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2255775034893 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2255775034893 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (56751779341 : Int) * 2255775034893 = (56751779341 : Int) * 2255775034893 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G021082F01LogDown = q11EdgeS005G021082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G021082F01LogH0 : Rat := ((437914159267595391782681570668162464004199350924761976000468283462498549129455517617136160662296073322741011625564775572175396 : Rat) / 437821751506713876048759276356653882467190879839973250431180326052748836596581338017159175628582982517560046763235430107221955)
def q11EdgeS005G021082F01LogH1 : Rat := ((28691250812018478908368086922244779237355257058307423155674788586583186521937866702095680622938778361 : Rat) / 86041061993137720858990447554833935972124774373566812186515233349814042355306301712770952961125830795)
def q11EdgeS005G021082F01LogH2 : Rat := ((3383300594238914413290478068420741639236049054705846185079636050890130211616 : Rat) / 16908854627323020235752117721129498403829037717755165545469388287024846503955)
def q11EdgeS005G021082F01LogH3 : Rat := ((94987931845517782472290808048289120127123777821965 : Rat) / 664588181932821939450545886296165546460460526529759)
def q11EdgeS005G021082F01LogH4 : Rat := ((2074174739579147964158684 : Rat) / 18657910362837223014245313)
def q11EdgeS005G021082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G021082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G021082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G021082F01LogP1 : Rat := ((3220764458369554394281 : Rat) / 5088521008046515367521449)
def q11EdgeS005G021082F01LogP2 : Rat := ((10373323696296529080932496979728396805506961 : Rat) / 25893046049330724913657631933616839472485475059601)
def q11EdgeS005G021082F01LogP3 : Rat := ((33410032276194554447896399576968277472489948277746478337484090041 : Rat) / 131757308784335222616250267956853234315550943255235056198462765872920881849)
def q11EdgeS005G021082F01LogP4 : Rat := ((107605844508147084699668274888368691797184954594922130240679305298214383570576219455521 : Rat) / 670449833712761461238886604323381319263309930183637497557261558569979550820568584774838594502279201)
def q11EdgeS005G021082F01LogP5 : Rat := ((346573079504680834525310950406473712268332741000982043553079827840076410883944512793656241467645990776275401 : Rat) / 3411598063688679553626695659921978304939149713038752600762444099112328596856477958575266303599347915721247117635600754082249)
def q11EdgeS005G021082F01LogP6 : Rat := ((1116230256696361880943353991774602066025805474612155493610345918675492989028692048210906900602333251473334629740762226801795381681 : Rat) / 17359988418090659618177446157030150439780758313845802253796490556919732288905520905044595088132540768504350558054236976527606525972570938035817658801)
theorem q11EdgeS005G021082F01LogH6_exact : hsum (q11EdgeS005G021082F01LogY ^ 2) 6 0 = q11EdgeS005G021082F01LogH6 := by
  have hBridge1 : q11EdgeS005G021082F01LogY = N3.frac (56751779341) (2255775034893) := by simp only [q11EdgeS005G021082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2255775034893 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2255775034893 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5088521008046515367521449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56751779341 : Int) * (56751779341 : Int) * (5088521008046515367521449 : Int) = (3220764458369554394281 : Int) * 2255775034893 * 2255775034893 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogY) = N3.frac (3220764458369554394281) (5088521008046515367521449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F01LogY ^ 2) = (q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogY) := pow_two q11EdgeS005G021082F01LogY
  have hBridge8 : (q11EdgeS005G021082F01LogY ^ 2) = N3.frac (3220764458369554394281) (5088521008046515367521449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G021082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G021082F01LogH5_exact : hsum (q11EdgeS005G021082F01LogY ^ 2) 5 1 = q11EdgeS005G021082F01LogH5 := by
  have hBridge1 : q11EdgeS005G021082F01LogY = N3.frac (56751779341) (2255775034893) := by simp only [q11EdgeS005G021082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2255775034893 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2255775034893 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5088521008046515367521449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56751779341 : Int) * (56751779341 : Int) * (5088521008046515367521449 : Int) = (3220764458369554394281 : Int) * 2255775034893 * 2255775034893 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogY) = N3.frac (3220764458369554394281) (5088521008046515367521449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F01LogY ^ 2) = (q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogY) := pow_two q11EdgeS005G021082F01LogY
  have hBridge8 : (q11EdgeS005G021082F01LogY ^ 2) = N3.frac (3220764458369554394281) (5088521008046515367521449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5088521008046515367521449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3220764458369554394281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5088521008046515367521449 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082F01LogY ^ 2) * q11EdgeS005G021082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G021082F01LogY ^ 2) * q11EdgeS005G021082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G021082F01LogY ^ 2) * q11EdgeS005G021082F01LogH6)) = q11EdgeS005G021082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082F01LogY ^ 2) 5 0 q11EdgeS005G021082F01LogH6 q11EdgeS005G021082F01LogH5 q11EdgeS005G021082F01LogH6_exact hBridge32
theorem q11EdgeS005G021082F01LogH4_exact : hsum (q11EdgeS005G021082F01LogY ^ 2) 4 2 = q11EdgeS005G021082F01LogH4 := by
  have hBridge1 : q11EdgeS005G021082F01LogY = N3.frac (56751779341) (2255775034893) := by simp only [q11EdgeS005G021082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2255775034893 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2255775034893 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5088521008046515367521449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56751779341 : Int) * (56751779341 : Int) * (5088521008046515367521449 : Int) = (3220764458369554394281 : Int) * 2255775034893 * 2255775034893 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogY) = N3.frac (3220764458369554394281) (5088521008046515367521449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F01LogY ^ 2) = (q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogY) := pow_two q11EdgeS005G021082F01LogY
  have hBridge8 : (q11EdgeS005G021082F01LogY ^ 2) = N3.frac (3220764458369554394281) (5088521008046515367521449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F01LogH4 = N3.frac (2074174739579147964158684) (18657910362837223014245313) := by simp only [q11EdgeS005G021082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5088521008046515367521449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (55973731088511669042735939 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3220764458369554394281 : Int) * (1 : Int) * (55973731088511669042735939 : Int) = (3220764458369554394281 : Int) * 5088521008046515367521449 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082F01LogY ^ 2) * q11EdgeS005G021082F01LogH5) = N3.frac (3220764458369554394281) (55973731088511669042735939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (55973731088511669042735939 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (18657910362837223014245313 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 55973731088511669042735939 + (3220764458369554394281 : Int) * 9) * (18657910362837223014245313 : Int) = (2074174739579147964158684 : Int) * 9 * 55973731088511669042735939 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G021082F01LogY ^ 2) * q11EdgeS005G021082F01LogH5)) = N3.frac (2074174739579147964158684) (18657910362837223014245313) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18657910362837223014245313 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (18657910362837223014245313 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2074174739579147964158684 : Int) * 18657910362837223014245313 = (2074174739579147964158684 : Int) * 18657910362837223014245313 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G021082F01LogY ^ 2) * q11EdgeS005G021082F01LogH5)) = q11EdgeS005G021082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082F01LogY ^ 2) 4 1 q11EdgeS005G021082F01LogH5 q11EdgeS005G021082F01LogH4 q11EdgeS005G021082F01LogH5_exact hBridge32
theorem q11EdgeS005G021082F01LogH3_exact : hsum (q11EdgeS005G021082F01LogY ^ 2) 3 3 = q11EdgeS005G021082F01LogH3 := by
  have hBridge1 : q11EdgeS005G021082F01LogY = N3.frac (56751779341) (2255775034893) := by simp only [q11EdgeS005G021082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2255775034893 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2255775034893 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5088521008046515367521449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56751779341 : Int) * (56751779341 : Int) * (5088521008046515367521449 : Int) = (3220764458369554394281 : Int) * 2255775034893 * 2255775034893 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogY) = N3.frac (3220764458369554394281) (5088521008046515367521449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F01LogY ^ 2) = (q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogY) := pow_two q11EdgeS005G021082F01LogY
  have hBridge8 : (q11EdgeS005G021082F01LogY ^ 2) = N3.frac (3220764458369554394281) (5088521008046515367521449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F01LogH3 = N3.frac (94987931845517782472290808048289120127123777821965) (664588181932821939450545886296165546460460526529759) := by simp only [q11EdgeS005G021082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082F01LogH4 = N3.frac (2074174739579147964158684) (18657910362837223014245313) := by simp only [q11EdgeS005G021082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5088521008046515367521449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (18657910362837223014245313 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (94941168847545991350077983756595078065780075218537 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3220764458369554394281 : Int) * (2074174739579147964158684 : Int) * (94941168847545991350077983756595078065780075218537 : Int) = (6680428281684446030403470242006008763386086204 : Int) * 5088521008046515367521449 * 18657910362837223014245313 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082F01LogY ^ 2) * q11EdgeS005G021082F01LogH4) = N3.frac (6680428281684446030403470242006008763386086204) (94941168847545991350077983756595078065780075218537) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (94941168847545991350077983756595078065780075218537 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (664588181932821939450545886296165546460460526529759 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 94941168847545991350077983756595078065780075218537 + (6680428281684446030403470242006008763386086204 : Int) * 7) * (664588181932821939450545886296165546460460526529759 : Int) = (94987931845517782472290808048289120127123777821965 : Int) * 7 * 94941168847545991350077983756595078065780075218537 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G021082F01LogY ^ 2) * q11EdgeS005G021082F01LogH4)) = N3.frac (94987931845517782472290808048289120127123777821965) (664588181932821939450545886296165546460460526529759) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (664588181932821939450545886296165546460460526529759 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (664588181932821939450545886296165546460460526529759 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (94987931845517782472290808048289120127123777821965 : Int) * 664588181932821939450545886296165546460460526529759 = (94987931845517782472290808048289120127123777821965 : Int) * 664588181932821939450545886296165546460460526529759 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G021082F01LogY ^ 2) * q11EdgeS005G021082F01LogH4)) = q11EdgeS005G021082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082F01LogY ^ 2) 3 2 q11EdgeS005G021082F01LogH4 q11EdgeS005G021082F01LogH3 q11EdgeS005G021082F01LogH4_exact hBridge32
theorem q11EdgeS005G021082F01LogH2_exact : hsum (q11EdgeS005G021082F01LogY ^ 2) 2 4 = q11EdgeS005G021082F01LogH2 := by
  have hBridge1 : q11EdgeS005G021082F01LogY = N3.frac (56751779341) (2255775034893) := by simp only [q11EdgeS005G021082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2255775034893 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2255775034893 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5088521008046515367521449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56751779341 : Int) * (56751779341 : Int) * (5088521008046515367521449 : Int) = (3220764458369554394281 : Int) * 2255775034893 * 2255775034893 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogY) = N3.frac (3220764458369554394281) (5088521008046515367521449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F01LogY ^ 2) = (q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogY) := pow_two q11EdgeS005G021082F01LogY
  have hBridge8 : (q11EdgeS005G021082F01LogY ^ 2) = N3.frac (3220764458369554394281) (5088521008046515367521449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F01LogH2 = N3.frac (3383300594238914413290478068420741639236049054705846185079636050890130211616) (16908854627323020235752117721129498403829037717755165545469388287024846503955) := by simp only [q11EdgeS005G021082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082F01LogH3 = N3.frac (94987931845517782472290808048289120127123777821965) (664588181932821939450545886296165546460460526529759) := by simp only [q11EdgeS005G021082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5088521008046515367521449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (664588181932821939450545886296165546460460526529759 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3381770925464604047150423544225899680765807543551033109093877657404969300791 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3220764458369554394281 : Int) * (94987931845517782472290808048289120127123777821965 : Int) * (3381770925464604047150423544225899680765807543551033109093877657404969300791 : Int) = (305933754862073228010904838968391694048302230962615197151678697032182165 : Int) * 5088521008046515367521449 * 664588181932821939450545886296165546460460526529759 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082F01LogY ^ 2) * q11EdgeS005G021082F01LogH3) = N3.frac (305933754862073228010904838968391694048302230962615197151678697032182165) (3381770925464604047150423544225899680765807543551033109093877657404969300791) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3381770925464604047150423544225899680765807543551033109093877657404969300791 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (16908854627323020235752117721129498403829037717755165545469388287024846503955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3381770925464604047150423544225899680765807543551033109093877657404969300791 + (305933754862073228010904838968391694048302230962615197151678697032182165 : Int) * 5) * (16908854627323020235752117721129498403829037717755165545469388287024846503955 : Int) = (3383300594238914413290478068420741639236049054705846185079636050890130211616 : Int) * 5 * 3381770925464604047150423544225899680765807543551033109093877657404969300791 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G021082F01LogY ^ 2) * q11EdgeS005G021082F01LogH3)) = N3.frac (3383300594238914413290478068420741639236049054705846185079636050890130211616) (16908854627323020235752117721129498403829037717755165545469388287024846503955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16908854627323020235752117721129498403829037717755165545469388287024846503955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16908854627323020235752117721129498403829037717755165545469388287024846503955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3383300594238914413290478068420741639236049054705846185079636050890130211616 : Int) * 16908854627323020235752117721129498403829037717755165545469388287024846503955 = (3383300594238914413290478068420741639236049054705846185079636050890130211616 : Int) * 16908854627323020235752117721129498403829037717755165545469388287024846503955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G021082F01LogY ^ 2) * q11EdgeS005G021082F01LogH3)) = q11EdgeS005G021082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082F01LogY ^ 2) 2 3 q11EdgeS005G021082F01LogH3 q11EdgeS005G021082F01LogH2 q11EdgeS005G021082F01LogH3_exact hBridge32
theorem q11EdgeS005G021082F01LogH1_exact : hsum (q11EdgeS005G021082F01LogY ^ 2) 1 5 = q11EdgeS005G021082F01LogH1 := by
  have hBridge1 : q11EdgeS005G021082F01LogY = N3.frac (56751779341) (2255775034893) := by simp only [q11EdgeS005G021082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2255775034893 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2255775034893 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5088521008046515367521449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56751779341 : Int) * (56751779341 : Int) * (5088521008046515367521449 : Int) = (3220764458369554394281 : Int) * 2255775034893 * 2255775034893 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogY) = N3.frac (3220764458369554394281) (5088521008046515367521449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F01LogY ^ 2) = (q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogY) := pow_two q11EdgeS005G021082F01LogY
  have hBridge8 : (q11EdgeS005G021082F01LogY ^ 2) = N3.frac (3220764458369554394281) (5088521008046515367521449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F01LogH1 = N3.frac (28691250812018478908368086922244779237355257058307423155674788586583186521937866702095680622938778361) (86041061993137720858990447554833935972124774373566812186515233349814042355306301712770952961125830795) := by simp only [q11EdgeS005G021082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082F01LogH2 = N3.frac (3383300594238914413290478068420741639236049054705846185079636050890130211616) (16908854627323020235752117721129498403829037717755165545469388287024846503955) := by simp only [q11EdgeS005G021082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5088521008046515367521449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16908854627323020235752117721129498403829037717755165545469388287024846503955 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (86041061993137720858990447554833935972124774373566812186515233349814042355306301712770952961125830795 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3220764458369554394281 : Int) * (3383300594238914413290478068420741639236049054705846185079636050890130211616 : Int) * (86041061993137720858990447554833935972124774373566812186515233349814042355306301712770952961125830795 : Int) = (10896814305905288704604403966800579980332267118485760169710803311839070169099464505362969230168096 : Int) * 5088521008046515367521449 * 16908854627323020235752117721129498403829037717755165545469388287024846503955 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082F01LogY ^ 2) * q11EdgeS005G021082F01LogH2) = N3.frac (10896814305905288704604403966800579980332267118485760169710803311839070169099464505362969230168096) (86041061993137720858990447554833935972124774373566812186515233349814042355306301712770952961125830795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (86041061993137720858990447554833935972124774373566812186515233349814042355306301712770952961125830795 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (86041061993137720858990447554833935972124774373566812186515233349814042355306301712770952961125830795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 86041061993137720858990447554833935972124774373566812186515233349814042355306301712770952961125830795 + (10896814305905288704604403966800579980332267118485760169710803311839070169099464505362969230168096 : Int) * 3) * (86041061993137720858990447554833935972124774373566812186515233349814042355306301712770952961125830795 : Int) = (28691250812018478908368086922244779237355257058307423155674788586583186521937866702095680622938778361 : Int) * 3 * 86041061993137720858990447554833935972124774373566812186515233349814042355306301712770952961125830795 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G021082F01LogY ^ 2) * q11EdgeS005G021082F01LogH2)) = N3.frac (28691250812018478908368086922244779237355257058307423155674788586583186521937866702095680622938778361) (86041061993137720858990447554833935972124774373566812186515233349814042355306301712770952961125830795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86041061993137720858990447554833935972124774373566812186515233349814042355306301712770952961125830795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (86041061993137720858990447554833935972124774373566812186515233349814042355306301712770952961125830795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (28691250812018478908368086922244779237355257058307423155674788586583186521937866702095680622938778361 : Int) * 86041061993137720858990447554833935972124774373566812186515233349814042355306301712770952961125830795 = (28691250812018478908368086922244779237355257058307423155674788586583186521937866702095680622938778361 : Int) * 86041061993137720858990447554833935972124774373566812186515233349814042355306301712770952961125830795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G021082F01LogY ^ 2) * q11EdgeS005G021082F01LogH2)) = q11EdgeS005G021082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082F01LogY ^ 2) 1 4 q11EdgeS005G021082F01LogH2 q11EdgeS005G021082F01LogH1 q11EdgeS005G021082F01LogH2_exact hBridge32
theorem q11EdgeS005G021082F01LogH0_exact : hsum (q11EdgeS005G021082F01LogY ^ 2) 0 6 = q11EdgeS005G021082F01LogH0 := by
  have hBridge1 : q11EdgeS005G021082F01LogY = N3.frac (56751779341) (2255775034893) := by simp only [q11EdgeS005G021082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2255775034893 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2255775034893 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5088521008046515367521449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56751779341 : Int) * (56751779341 : Int) * (5088521008046515367521449 : Int) = (3220764458369554394281 : Int) * 2255775034893 * 2255775034893 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogY) = N3.frac (3220764458369554394281) (5088521008046515367521449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F01LogY ^ 2) = (q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogY) := pow_two q11EdgeS005G021082F01LogY
  have hBridge8 : (q11EdgeS005G021082F01LogY ^ 2) = N3.frac (3220764458369554394281) (5088521008046515367521449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F01LogH0 = N3.frac (437914159267595391782681570668162464004199350924761976000468283462498549129455517617136160662296073322741011625564775572175396) (437821751506713876048759276356653882467190879839973250431180326052748836596581338017159175628582982517560046763235430107221955) := by simp only [q11EdgeS005G021082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082F01LogH1 = N3.frac (28691250812018478908368086922244779237355257058307423155674788586583186521937866702095680622938778361) (86041061993137720858990447554833935972124774373566812186515233349814042355306301712770952961125830795) := by simp only [q11EdgeS005G021082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5088521008046515367521449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (86041061993137720858990447554833935972124774373566812186515233349814042355306301712770952961125830795 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (437821751506713876048759276356653882467190879839973250431180326052748836596581338017159175628582982517560046763235430107221955 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3220764458369554394281 : Int) * (28691250812018478908368086922244779237355257058307423155674788586583186521937866702095680622938778361 : Int) * (437821751506713876048759276356653882467190879839973250431180326052748836596581338017159175628582982517560046763235430107221955 : Int) = (92407760881515733922294311508581537008471084788725569287957409749712532874179599976985033713090805180964862329345464953441 : Int) * 5088521008046515367521449 * 86041061993137720858990447554833935972124774373566812186515233349814042355306301712770952961125830795 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082F01LogY ^ 2) * q11EdgeS005G021082F01LogH1) = N3.frac (92407760881515733922294311508581537008471084788725569287957409749712532874179599976985033713090805180964862329345464953441) (437821751506713876048759276356653882467190879839973250431180326052748836596581338017159175628582982517560046763235430107221955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (437821751506713876048759276356653882467190879839973250431180326052748836596581338017159175628582982517560046763235430107221955 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (437821751506713876048759276356653882467190879839973250431180326052748836596581338017159175628582982517560046763235430107221955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 437821751506713876048759276356653882467190879839973250431180326052748836596581338017159175628582982517560046763235430107221955 + (92407760881515733922294311508581537008471084788725569287957409749712532874179599976985033713090805180964862329345464953441 : Int) * 1) * (437821751506713876048759276356653882467190879839973250431180326052748836596581338017159175628582982517560046763235430107221955 : Int) = (437914159267595391782681570668162464004199350924761976000468283462498549129455517617136160662296073322741011625564775572175396 : Int) * 1 * 437821751506713876048759276356653882467190879839973250431180326052748836596581338017159175628582982517560046763235430107221955 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G021082F01LogY ^ 2) * q11EdgeS005G021082F01LogH1)) = N3.frac (437914159267595391782681570668162464004199350924761976000468283462498549129455517617136160662296073322741011625564775572175396) (437821751506713876048759276356653882467190879839973250431180326052748836596581338017159175628582982517560046763235430107221955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (437821751506713876048759276356653882467190879839973250431180326052748836596581338017159175628582982517560046763235430107221955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (437821751506713876048759276356653882467190879839973250431180326052748836596581338017159175628582982517560046763235430107221955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (437914159267595391782681570668162464004199350924761976000468283462498549129455517617136160662296073322741011625564775572175396 : Int) * 437821751506713876048759276356653882467190879839973250431180326052748836596581338017159175628582982517560046763235430107221955 = (437914159267595391782681570668162464004199350924761976000468283462498549129455517617136160662296073322741011625564775572175396 : Int) * 437821751506713876048759276356653882467190879839973250431180326052748836596581338017159175628582982517560046763235430107221955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G021082F01LogY ^ 2) * q11EdgeS005G021082F01LogH1)) = q11EdgeS005G021082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082F01LogY ^ 2) 0 5 q11EdgeS005G021082F01LogH1 q11EdgeS005G021082F01LogH0 q11EdgeS005G021082F01LogH1_exact hBridge32
theorem q11EdgeS005G021082F01LogP0_exact : (q11EdgeS005G021082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G021082F01LogP0 := by
  have hBridge1 : q11EdgeS005G021082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G021082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G021082F01LogP1_exact : (q11EdgeS005G021082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G021082F01LogP1 := by
  have hBridge1 : q11EdgeS005G021082F01LogP1 = N3.frac (3220764458369554394281) (5088521008046515367521449) := by simp only [q11EdgeS005G021082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082F01LogY = N3.frac (56751779341) (2255775034893) := by simp only [q11EdgeS005G021082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2255775034893 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2255775034893 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5088521008046515367521449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (56751779341 : Int) * (56751779341 : Int) * (5088521008046515367521449 : Int) = (3220764458369554394281 : Int) * 2255775034893 * 2255775034893 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogY) = N3.frac (3220764458369554394281) (5088521008046515367521449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F01LogY ^ 2) = (q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogY) := pow_two q11EdgeS005G021082F01LogY
  have hBridge10 : (q11EdgeS005G021082F01LogY ^ 2) = N3.frac (3220764458369554394281) (5088521008046515367521449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5088521008046515367521449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5088521008046515367521449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (3220764458369554394281 : Int) * (5088521008046515367521449 : Int) = (3220764458369554394281 : Int) * 1 * 5088521008046515367521449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082F01LogP0 * (q11EdgeS005G021082F01LogY ^ 2)) = N3.frac (3220764458369554394281) (5088521008046515367521449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5088521008046515367521449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5088521008046515367521449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3220764458369554394281 : Int) * 5088521008046515367521449 = (3220764458369554394281 : Int) * 5088521008046515367521449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082F01LogP0 * (q11EdgeS005G021082F01LogY ^ 2)) = q11EdgeS005G021082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F01LogY ^ 2) 0 q11EdgeS005G021082F01LogP0 q11EdgeS005G021082F01LogP1 q11EdgeS005G021082F01LogP0_exact hBridge19
theorem q11EdgeS005G021082F01LogP2_exact : (q11EdgeS005G021082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G021082F01LogP2 := by
  have hBridge1 : q11EdgeS005G021082F01LogP2 = N3.frac (10373323696296529080932496979728396805506961) (25893046049330724913657631933616839472485475059601) := by simp only [q11EdgeS005G021082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082F01LogP1 = N3.frac (3220764458369554394281) (5088521008046515367521449) := by simp only [q11EdgeS005G021082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082F01LogY = N3.frac (56751779341) (2255775034893) := by simp only [q11EdgeS005G021082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2255775034893 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2255775034893 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5088521008046515367521449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (56751779341 : Int) * (56751779341 : Int) * (5088521008046515367521449 : Int) = (3220764458369554394281 : Int) * 2255775034893 * 2255775034893 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogY) = N3.frac (3220764458369554394281) (5088521008046515367521449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F01LogY ^ 2) = (q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogY) := pow_two q11EdgeS005G021082F01LogY
  have hBridge10 : (q11EdgeS005G021082F01LogY ^ 2) = N3.frac (3220764458369554394281) (5088521008046515367521449) := hBridge9.trans hBridge8
  have hInt11 : (5088521008046515367521449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5088521008046515367521449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (25893046049330724913657631933616839472485475059601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3220764458369554394281 : Int) * (3220764458369554394281 : Int) * (25893046049330724913657631933616839472485475059601 : Int) = (10373323696296529080932496979728396805506961 : Int) * 5088521008046515367521449 * 5088521008046515367521449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082F01LogP1 * (q11EdgeS005G021082F01LogY ^ 2)) = N3.frac (10373323696296529080932496979728396805506961) (25893046049330724913657631933616839472485475059601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25893046049330724913657631933616839472485475059601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (25893046049330724913657631933616839472485475059601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10373323696296529080932496979728396805506961 : Int) * 25893046049330724913657631933616839472485475059601 = (10373323696296529080932496979728396805506961 : Int) * 25893046049330724913657631933616839472485475059601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082F01LogP1 * (q11EdgeS005G021082F01LogY ^ 2)) = q11EdgeS005G021082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F01LogY ^ 2) 1 q11EdgeS005G021082F01LogP1 q11EdgeS005G021082F01LogP2 q11EdgeS005G021082F01LogP1_exact hBridge19
theorem q11EdgeS005G021082F01LogP3_exact : (q11EdgeS005G021082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G021082F01LogP3 := by
  have hBridge1 : q11EdgeS005G021082F01LogP3 = N3.frac (33410032276194554447896399576968277472489948277746478337484090041) (131757308784335222616250267956853234315550943255235056198462765872920881849) := by simp only [q11EdgeS005G021082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082F01LogP2 = N3.frac (10373323696296529080932496979728396805506961) (25893046049330724913657631933616839472485475059601) := by simp only [q11EdgeS005G021082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082F01LogY = N3.frac (56751779341) (2255775034893) := by simp only [q11EdgeS005G021082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2255775034893 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2255775034893 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5088521008046515367521449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (56751779341 : Int) * (56751779341 : Int) * (5088521008046515367521449 : Int) = (3220764458369554394281 : Int) * 2255775034893 * 2255775034893 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogY) = N3.frac (3220764458369554394281) (5088521008046515367521449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F01LogY ^ 2) = (q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogY) := pow_two q11EdgeS005G021082F01LogY
  have hBridge10 : (q11EdgeS005G021082F01LogY ^ 2) = N3.frac (3220764458369554394281) (5088521008046515367521449) := hBridge9.trans hBridge8
  have hInt11 : (25893046049330724913657631933616839472485475059601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5088521008046515367521449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (131757308784335222616250267956853234315550943255235056198462765872920881849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10373323696296529080932496979728396805506961 : Int) * (3220764458369554394281 : Int) * (131757308784335222616250267956853234315550943255235056198462765872920881849 : Int) = (33410032276194554447896399576968277472489948277746478337484090041 : Int) * 25893046049330724913657631933616839472485475059601 * 5088521008046515367521449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082F01LogP2 * (q11EdgeS005G021082F01LogY ^ 2)) = N3.frac (33410032276194554447896399576968277472489948277746478337484090041) (131757308784335222616250267956853234315550943255235056198462765872920881849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (131757308784335222616250267956853234315550943255235056198462765872920881849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (131757308784335222616250267956853234315550943255235056198462765872920881849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (33410032276194554447896399576968277472489948277746478337484090041 : Int) * 131757308784335222616250267956853234315550943255235056198462765872920881849 = (33410032276194554447896399576968277472489948277746478337484090041 : Int) * 131757308784335222616250267956853234315550943255235056198462765872920881849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082F01LogP2 * (q11EdgeS005G021082F01LogY ^ 2)) = q11EdgeS005G021082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F01LogY ^ 2) 2 q11EdgeS005G021082F01LogP2 q11EdgeS005G021082F01LogP3 q11EdgeS005G021082F01LogP2_exact hBridge19
theorem q11EdgeS005G021082F01LogP4_exact : (q11EdgeS005G021082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G021082F01LogP4 := by
  have hBridge1 : q11EdgeS005G021082F01LogP4 = N3.frac (107605844508147084699668274888368691797184954594922130240679305298214383570576219455521) (670449833712761461238886604323381319263309930183637497557261558569979550820568584774838594502279201) := by simp only [q11EdgeS005G021082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082F01LogP3 = N3.frac (33410032276194554447896399576968277472489948277746478337484090041) (131757308784335222616250267956853234315550943255235056198462765872920881849) := by simp only [q11EdgeS005G021082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082F01LogY = N3.frac (56751779341) (2255775034893) := by simp only [q11EdgeS005G021082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2255775034893 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2255775034893 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5088521008046515367521449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (56751779341 : Int) * (56751779341 : Int) * (5088521008046515367521449 : Int) = (3220764458369554394281 : Int) * 2255775034893 * 2255775034893 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogY) = N3.frac (3220764458369554394281) (5088521008046515367521449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F01LogY ^ 2) = (q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogY) := pow_two q11EdgeS005G021082F01LogY
  have hBridge10 : (q11EdgeS005G021082F01LogY ^ 2) = N3.frac (3220764458369554394281) (5088521008046515367521449) := hBridge9.trans hBridge8
  have hInt11 : (131757308784335222616250267956853234315550943255235056198462765872920881849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5088521008046515367521449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (670449833712761461238886604323381319263309930183637497557261558569979550820568584774838594502279201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (33410032276194554447896399576968277472489948277746478337484090041 : Int) * (3220764458369554394281 : Int) * (670449833712761461238886604323381319263309930183637497557261558569979550820568584774838594502279201 : Int) = (107605844508147084699668274888368691797184954594922130240679305298214383570576219455521 : Int) * 131757308784335222616250267956853234315550943255235056198462765872920881849 * 5088521008046515367521449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082F01LogP3 * (q11EdgeS005G021082F01LogY ^ 2)) = N3.frac (107605844508147084699668274888368691797184954594922130240679305298214383570576219455521) (670449833712761461238886604323381319263309930183637497557261558569979550820568584774838594502279201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (670449833712761461238886604323381319263309930183637497557261558569979550820568584774838594502279201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (670449833712761461238886604323381319263309930183637497557261558569979550820568584774838594502279201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (107605844508147084699668274888368691797184954594922130240679305298214383570576219455521 : Int) * 670449833712761461238886604323381319263309930183637497557261558569979550820568584774838594502279201 = (107605844508147084699668274888368691797184954594922130240679305298214383570576219455521 : Int) * 670449833712761461238886604323381319263309930183637497557261558569979550820568584774838594502279201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082F01LogP3 * (q11EdgeS005G021082F01LogY ^ 2)) = q11EdgeS005G021082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F01LogY ^ 2) 3 q11EdgeS005G021082F01LogP3 q11EdgeS005G021082F01LogP4 q11EdgeS005G021082F01LogP3_exact hBridge19
theorem q11EdgeS005G021082F01LogP5_exact : (q11EdgeS005G021082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G021082F01LogP5 := by
  have hBridge1 : q11EdgeS005G021082F01LogP5 = N3.frac (346573079504680834525310950406473712268332741000982043553079827840076410883944512793656241467645990776275401) (3411598063688679553626695659921978304939149713038752600762444099112328596856477958575266303599347915721247117635600754082249) := by simp only [q11EdgeS005G021082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082F01LogP4 = N3.frac (107605844508147084699668274888368691797184954594922130240679305298214383570576219455521) (670449833712761461238886604323381319263309930183637497557261558569979550820568584774838594502279201) := by simp only [q11EdgeS005G021082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082F01LogY = N3.frac (56751779341) (2255775034893) := by simp only [q11EdgeS005G021082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2255775034893 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2255775034893 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5088521008046515367521449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (56751779341 : Int) * (56751779341 : Int) * (5088521008046515367521449 : Int) = (3220764458369554394281 : Int) * 2255775034893 * 2255775034893 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogY) = N3.frac (3220764458369554394281) (5088521008046515367521449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F01LogY ^ 2) = (q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogY) := pow_two q11EdgeS005G021082F01LogY
  have hBridge10 : (q11EdgeS005G021082F01LogY ^ 2) = N3.frac (3220764458369554394281) (5088521008046515367521449) := hBridge9.trans hBridge8
  have hInt11 : (670449833712761461238886604323381319263309930183637497557261558569979550820568584774838594502279201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5088521008046515367521449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3411598063688679553626695659921978304939149713038752600762444099112328596856477958575266303599347915721247117635600754082249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (107605844508147084699668274888368691797184954594922130240679305298214383570576219455521 : Int) * (3220764458369554394281 : Int) * (3411598063688679553626695659921978304939149713038752600762444099112328596856477958575266303599347915721247117635600754082249 : Int) = (346573079504680834525310950406473712268332741000982043553079827840076410883944512793656241467645990776275401 : Int) * 670449833712761461238886604323381319263309930183637497557261558569979550820568584774838594502279201 * 5088521008046515367521449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082F01LogP4 * (q11EdgeS005G021082F01LogY ^ 2)) = N3.frac (346573079504680834525310950406473712268332741000982043553079827840076410883944512793656241467645990776275401) (3411598063688679553626695659921978304939149713038752600762444099112328596856477958575266303599347915721247117635600754082249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3411598063688679553626695659921978304939149713038752600762444099112328596856477958575266303599347915721247117635600754082249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3411598063688679553626695659921978304939149713038752600762444099112328596856477958575266303599347915721247117635600754082249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (346573079504680834525310950406473712268332741000982043553079827840076410883944512793656241467645990776275401 : Int) * 3411598063688679553626695659921978304939149713038752600762444099112328596856477958575266303599347915721247117635600754082249 = (346573079504680834525310950406473712268332741000982043553079827840076410883944512793656241467645990776275401 : Int) * 3411598063688679553626695659921978304939149713038752600762444099112328596856477958575266303599347915721247117635600754082249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082F01LogP4 * (q11EdgeS005G021082F01LogY ^ 2)) = q11EdgeS005G021082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F01LogY ^ 2) 4 q11EdgeS005G021082F01LogP4 q11EdgeS005G021082F01LogP5 q11EdgeS005G021082F01LogP4_exact hBridge19
theorem q11EdgeS005G021082F01LogP6_exact : (q11EdgeS005G021082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G021082F01LogP6 := by
  have hBridge1 : q11EdgeS005G021082F01LogP6 = N3.frac (1116230256696361880943353991774602066025805474612155493610345918675492989028692048210906900602333251473334629740762226801795381681) (17359988418090659618177446157030150439780758313845802253796490556919732288905520905044595088132540768504350558054236976527606525972570938035817658801) := by simp only [q11EdgeS005G021082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082F01LogP5 = N3.frac (346573079504680834525310950406473712268332741000982043553079827840076410883944512793656241467645990776275401) (3411598063688679553626695659921978304939149713038752600762444099112328596856477958575266303599347915721247117635600754082249) := by simp only [q11EdgeS005G021082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082F01LogY = N3.frac (56751779341) (2255775034893) := by simp only [q11EdgeS005G021082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2255775034893 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2255775034893 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5088521008046515367521449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (56751779341 : Int) * (56751779341 : Int) * (5088521008046515367521449 : Int) = (3220764458369554394281 : Int) * 2255775034893 * 2255775034893 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogY) = N3.frac (3220764458369554394281) (5088521008046515367521449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F01LogY ^ 2) = (q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogY) := pow_two q11EdgeS005G021082F01LogY
  have hBridge10 : (q11EdgeS005G021082F01LogY ^ 2) = N3.frac (3220764458369554394281) (5088521008046515367521449) := hBridge9.trans hBridge8
  have hInt11 : (3411598063688679553626695659921978304939149713038752600762444099112328596856477958575266303599347915721247117635600754082249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5088521008046515367521449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17359988418090659618177446157030150439780758313845802253796490556919732288905520905044595088132540768504350558054236976527606525972570938035817658801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (346573079504680834525310950406473712268332741000982043553079827840076410883944512793656241467645990776275401 : Int) * (3220764458369554394281 : Int) * (17359988418090659618177446157030150439780758313845802253796490556919732288905520905044595088132540768504350558054236976527606525972570938035817658801 : Int) = (1116230256696361880943353991774602066025805474612155493610345918675492989028692048210906900602333251473334629740762226801795381681 : Int) * 3411598063688679553626695659921978304939149713038752600762444099112328596856477958575266303599347915721247117635600754082249 * 5088521008046515367521449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082F01LogP5 * (q11EdgeS005G021082F01LogY ^ 2)) = N3.frac (1116230256696361880943353991774602066025805474612155493610345918675492989028692048210906900602333251473334629740762226801795381681) (17359988418090659618177446157030150439780758313845802253796490556919732288905520905044595088132540768504350558054236976527606525972570938035817658801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17359988418090659618177446157030150439780758313845802253796490556919732288905520905044595088132540768504350558054236976527606525972570938035817658801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (17359988418090659618177446157030150439780758313845802253796490556919732288905520905044595088132540768504350558054236976527606525972570938035817658801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1116230256696361880943353991774602066025805474612155493610345918675492989028692048210906900602333251473334629740762226801795381681 : Int) * 17359988418090659618177446157030150439780758313845802253796490556919732288905520905044595088132540768504350558054236976527606525972570938035817658801 = (1116230256696361880943353991774602066025805474612155493610345918675492989028692048210906900602333251473334629740762226801795381681 : Int) * 17359988418090659618177446157030150439780758313845802253796490556919732288905520905044595088132540768504350558054236976527606525972570938035817658801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082F01LogP5 * (q11EdgeS005G021082F01LogY ^ 2)) = q11EdgeS005G021082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F01LogY ^ 2) 5 q11EdgeS005G021082F01LogP5 q11EdgeS005G021082F01LogP6 q11EdgeS005G021082F01LogP5_exact hBridge19
def q11EdgeS005G021082F01LogPositive : QI := ⟨((98723902471 : Rat) / 68719476736), ((789791219769 : Rat) / 549755813888)⟩
theorem q11EdgeS005G021082F01LogPositive_exact : logPos q11EdgeS005G021082F01LogArgument q11EdgeS005G021082F01LogK = q11EdgeS005G021082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G021082F01LogArgument q11EdgeS005G021082F01LogK q11EdgeS005G021082F01LogDown q11EdgeS005G021082F01LogUp q11EdgeS005G021082F01LogY q11EdgeS005G021082F01LogH0 q11EdgeS005G021082F01LogP6 q11EdgeS005G021082F01LogPositive
    q11EdgeS005G021082F01LogDown_exact q11EdgeS005G021082F01LogUp_exact q11EdgeS005G021082F01LogY_exact q11EdgeS005G021082F01LogH0_exact q11EdgeS005G021082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082F01LogDown = N3.frac (1156263407117) (1099511627776) := by simp only [q11EdgeS005G021082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G021082F01LogUp = N3.frac (578131703559) (549755813888) := by simp only [q11EdgeS005G021082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G021082F01LogY = N3.frac (56751779341) (2255775034893) := by simp only [q11EdgeS005G021082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G021082F01LogH0 = N3.frac (437914159267595391782681570668162464004199350924761976000468283462498549129455517617136160662296073322741011625564775572175396) (437821751506713876048759276356653882467190879839973250431180326052748836596581338017159175628582982517560046763235430107221955) := by simp only [q11EdgeS005G021082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G021082F01LogP6 = N3.frac (1116230256696361880943353991774602066025805474612155493610345918675492989028692048210906900602333251473334629740762226801795381681) (17359988418090659618177446157030150439780758313845802253796490556919732288905520905044595088132540768504350558054236976527606525972570938035817658801) := by simp only [q11EdgeS005G021082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1156263407117 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G021082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2255775034893 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2255775034893 ≤ (56751779341 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G021082F01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2255775034893 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (437821751506713876048759276356653882467190879839973250431180326052748836596581338017159175628582982517560046763235430107221955 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (987627376781971869067657233592788341635151427898707029247582427296814623832218423130169866836301892596695023472560114059692468271420675815 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (56751779341 : Int) * (437914159267595391782681570668162464004199350924761976000468283462498549129455517617136160662296073322741011625564775572175396 : Int) * (987627376781971869067657233592788341635151427898707029247582427296814623832218423130169866836301892596695023472560114059692468271420675815 : Int) = (24852407737054103846119189123826854091105176861057515954925713735732757108727507179282649510258551171622954569065167857774285093141294036 : Int) * 2255775034893 * 437821751506713876048759276356653882467190879839973250431180326052748836596581338017159175628582982517560046763235430107221955 := by decide +kernel
  have hBridge21 : (q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogH0) = N3.frac (24852407737054103846119189123826854091105176861057515954925713735732757108727507179282649510258551171622954569065167857774285093141294036) (987627376781971869067657233592788341635151427898707029247582427296814623832218423130169866836301892596695023472560114059692468271420675815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (987627376781971869067657233592788341635151427898707029247582427296814623832218423130169866836301892596695023472560114059692468271420675815 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (987627376781971869067657233592788341635151427898707029247582427296814623832218423130169866836301892596695023472560114059692468271420675815 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (24852407737054103846119189123826854091105176861057515954925713735732757108727507179282649510258551171622954569065167857774285093141294036 : Int) * (987627376781971869067657233592788341635151427898707029247582427296814623832218423130169866836301892596695023472560114059692468271420675815 : Int) = (49704815474108207692238378247653708182210353722115031909851427471465514217455014358565299020517102343245909138130335715548570186282588072 : Int) * 1 * 987627376781971869067657233592788341635151427898707029247582427296814623832218423130169866836301892596695023472560114059692468271420675815 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogH0)) = N3.frac (49704815474108207692238378247653708182210353722115031909851427471465514217455014358565299020517102343245909138130335715548570186282588072) (987627376781971869067657233592788341635151427898707029247582427296814623832218423130169866836301892596695023472560114059692468271420675815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2255775034893 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (17359988418090659618177446157030150439780758313845802253796490556919732288905520905044595088132540768504350558054236976527606525972570938035817658801 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (39160228479560533572631614661940316365549479380685514424079356527756554106606070176357312424653238562281646415517100437913052433103550718508664320165611343543293 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (56751779341 : Int) * (1116230256696361880943353991774602066025805474612155493610345918675492989028692048210906900602333251473334629740762226801795381681 : Int) * (39160228479560533572631614661940316365549479380685514424079356527756554106606070176357312424653238562281646415517100437913052433103550718508664320165611343543293 : Int) = (63348053221779717104780938661643745459179225106978826129755287011351509097748865037906722252477836677361750052501673928603287643792985652221 : Int) * 2255775034893 * 17359988418090659618177446157030150439780758313845802253796490556919732288905520905044595088132540768504350558054236976527606525972570938035817658801 := by decide +kernel
  have hBridge31 : (q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogP6) = N3.frac (63348053221779717104780938661643745459179225106978826129755287011351509097748865037906722252477836677361750052501673928603287643792985652221) (39160228479560533572631614661940316365549479380685514424079356527756554106606070176357312424653238562281646415517100437913052433103550718508664320165611343543293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2255775034893 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2255775034893 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5088521008046515367521449 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (56751779341 : Int) * (56751779341 : Int) * (5088521008046515367521449 : Int) = (3220764458369554394281 : Int) * 2255775034893 * 2255775034893 := by decide +kernel
  have hBridge36 : (q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogY) = N3.frac (3220764458369554394281) (5088521008046515367521449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G021082F01LogY ^ 2) = (q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogY) := pow_two q11EdgeS005G021082F01LogY
  have hBridge38 : (q11EdgeS005G021082F01LogY ^ 2) = N3.frac (3220764458369554394281) (5088521008046515367521449) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5088521008046515367521449 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5088521008046515367521449 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5088521008046515367521449 - (3220764458369554394281 : Int) * 1) * (5088521008046515367521449 : Int) = (5085300243588145813127168 : Int) * 1 * 5088521008046515367521449 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G021082F01LogY ^ 2)) = N3.frac (5085300243588145813127168) (5088521008046515367521449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (39160228479560533572631614661940316365549479380685514424079356527756554106606070176357312424653238562281646415517100437913052433103550718508664320165611343543293 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5088521008046515367521449 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (39135442127717010470439009976805072190133712874113356589510601731249440209212641010894807116386163396632382285889309350370815243838138450987985295265163405950976 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5085300243588145813127168 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (63348053221779717104780938661643745459179225106978826129755287011351509097748865037906722252477836677361750052501673928603287643792985652221 : Int) * 5088521008046515367521449 * (39135442127717010470439009976805072190133712874113356589510601731249440209212641010894807116386163396632382285889309350370815243838138450987985295265163405950976 : Int) = (63348053221779717104780938661643745459179225106978826129755287011351509097748865037906722252477836677361750052501673928603287643792985652221 : Int) * 39160228479560533572631614661940316365549479380685514424079356527756554106606070176357312424653238562281646415517100437913052433103550718508664320165611343543293 * (5085300243588145813127168 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogP6) / ((1 : Rat) - (q11EdgeS005G021082F01LogY ^ 2))) = N3.frac (63348053221779717104780938661643745459179225106978826129755287011351509097748865037906722252477836677361750052501673928603287643792985652221) (39135442127717010470439009976805072190133712874113356589510601731249440209212641010894807116386163396632382285889309350370815243838138450987985295265163405950976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (39135442127717010470439009976805072190133712874113356589510601731249440209212641010894807116386163396632382285889309350370815243838138450987985295265163405950976 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (19567721063858505235219504988402536095066856437056678294755300865624720104606320505447403558193081698316191142944654675185407621919069225493992647632581702975488 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (63348053221779717104780938661643745459179225106978826129755287011351509097748865037906722252477836677361750052501673928603287643792985652221 : Int) * (19567721063858505235219504988402536095066856437056678294755300865624720104606320505447403558193081698316191142944654675185407621919069225493992647632581702975488 : Int) = (63348053221779717104780938661643745459179225106978826129755287011351509097748865037906722252477836677361750052501673928603287643792985652221 : Int) * 1 * 39135442127717010470439009976805072190133712874113356589510601731249440209212641010894807116386163396632382285889309350370815243838138450987985295265163405950976 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogP6) / ((1 : Rat) - (q11EdgeS005G021082F01LogY ^ 2)))) = N3.frac (63348053221779717104780938661643745459179225106978826129755287011351509097748865037906722252477836677361750052501673928603287643792985652221) (19567721063858505235219504988402536095066856437056678294755300865624720104606320505447403558193081698316191142944654675185407621919069225493992647632581702975488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS005G021082F01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G021082F01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G021082F01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G021082F01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((578131703559 : Int) * 1099511627776 - (1156263407117 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G021082F01LogUp - q11EdgeS005G021082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1156263407117 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1156263407117 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1156263407117 : Int) = (1 : Int) * 1099511627776 * (1156263407117 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G021082F01LogUp - q11EdgeS005G021082F01LogDown) / q11EdgeS005G021082F01LogDown) = N3.frac (1) (1156263407117) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (987627376781971869067657233592788341635151427898707029247582427296814623832218423130169866836301892596695023472560114059692468271420675815 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (19567721063858505235219504988402536095066856437056678294755300865624720104606320505447403558193081698316191142944654675185407621919069225493992647632581702975488 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1076224658512217787937072774362139485228677104038117306211541547609359605753347627799607195700619493407390512861956007135197419205548807402169595619791993663651840 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((49704815474108207692238378247653708182210353722115031909851427471465514217455014358565299020517102343245909138130335715548570186282588072 : Int) * 19567721063858505235219504988402536095066856437056678294755300865624720104606320505447403558193081698316191142944654675185407621919069225493992647632581702975488 - (63348053221779717104780938661643745459179225106978826129755287011351509097748865037906722252477836677361750052501673928603287643792985652221 : Int) * 987627376781971869067657233592788341635151427898707029247582427296814623832218423130169866836301892596695023472560114059692468271420675815) * (1076224658512217787937072774362139485228677104038117306211541547609359605753347627799607195700619493407390512861956007135197419205548807402169595619791993663651840 : Int) = (54163695050997065974870751720099637784719857449283025492776528190290783830035933110538538920321025945141799833143105969825049651241138535644844096477041509686437 : Int) * 987627376781971869067657233592788341635151427898707029247582427296814623832218423130169866836301892596695023472560114059692468271420675815 * 19567721063858505235219504988402536095066856437056678294755300865624720104606320505447403558193081698316191142944654675185407621919069225493992647632581702975488 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogP6) / ((1 : Rat) - (q11EdgeS005G021082F01LogY ^ 2))))) = N3.frac (54163695050997065974870751720099637784719857449283025492776528190290783830035933110538538920321025945141799833143105969825049651241138535644844096477041509686437) (1076224658512217787937072774362139485228677104038117306211541547609359605753347627799607195700619493407390512861956007135197419205548807402169595619791993663651840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G021082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1076224658512217787937072774362139485228677104038117306211541547609359605753347627799607195700619493407390512861956007135197419205548807402169595619791993663651840 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (102636781550618914407450940548147152445666990665256243344453959237037621093115580348931045122205685940493632589526749337692014618449097385613402902583312384000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((54163695050997065974870751720099637784719857449283025492776528190290783830035933110538538920321025945141799833143105969825049651241138535644844096477041509686437 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1076224658512217787937072774362139485228677104038117306211541547609359605753347627799607195700619493407390512861956007135197419205548807402169595619791993663651840) * (102636781550618914407450940548147152445666990665256243344453959237037621093115580348931045122205685940493632589526749337692014618449097385613402902583312384000000000000000000000 : Int) = (147450243992296645670830600548793526956696307637350814452804921429094870029742536814315027828133972387042098884615547365908197272183331321607644733036210541880713592335516543381 : Int) * 1076224658512217787937072774362139485228677104038117306211541547609359605753347627799607195700619493407390512861956007135197419205548807402169595619791993663651840 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogP6) / ((1 : Rat) - (q11EdgeS005G021082F01LogY ^ 2))))) + ((q11EdgeS005G021082F01LogK : Rat) * L2.lo)) = N3.frac (147450243992296645670830600548793526956696307637350814452804921429094870029742536814315027828133972387042098884615547365908197272183331321607644733036210541880713592335516543381) (102636781550618914407450940548147152445666990665256243344453959237037621093115580348931045122205685940493632589526749337692014618449097385613402902583312384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (987627376781971869067657233592788341635151427898707029247582427296814623832218423130169866836301892596695023472560114059692468271420675815 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (19567721063858505235219504988402536095066856437056678294755300865624720104606320505447403558193081698316191142944654675185407621919069225493992647632581702975488 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1076224658512217787937072774362139485228677104038117306211541547609359605753347627799607195700619493407390512861956007135197419205548807402169595619791993663651840 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((49704815474108207692238378247653708182210353722115031909851427471465514217455014358565299020517102343245909138130335715548570186282588072 : Int) * 19567721063858505235219504988402536095066856437056678294755300865624720104606320505447403558193081698316191142944654675185407621919069225493992647632581702975488 + (63348053221779717104780938661643745459179225106978826129755287011351509097748865037906722252477836677361750052501673928603287643792985652221 : Int) * 987627376781971869067657233592788341635151427898707029247582427296814623832218423130169866836301892596695023472560114059692468271420675815) * (1076224658512217787937072774362139485228677104038117306211541547609359605753347627799607195700619493407390512861956007135197419205548807402169595619791993663651840 : Int) = (54163695050997065981839037574495406666245760702063837493286242952058454704309014681787204921073401099311539280915668004334842157016322667791205737294269931430747 : Int) * 987627376781971869067657233592788341635151427898707029247582427296814623832218423130169866836301892596695023472560114059692468271420675815 * 19567721063858505235219504988402536095066856437056678294755300865624720104606320505447403558193081698316191142944654675185407621919069225493992647632581702975488 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogP6) / ((1 : Rat) - (q11EdgeS005G021082F01LogY ^ 2))))) = N3.frac (54163695050997065981839037574495406666245760702063837493286242952058454704309014681787204921073401099311539280915668004334842157016322667791205737294269931430747) (1076224658512217787937072774362139485228677104038117306211541547609359605753347627799607195700619493407390512861956007135197419205548807402169595619791993663651840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1076224658512217787937072774362139485228677104038117306211541547609359605753347627799607195700619493407390512861956007135197419205548807402169595619791993663651840 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1156263407117 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1076224658512217787937072774362139485228677104038117306211541547609359605753347627799607195700619493407390512861956007135197419205548807402169595619791993663651840 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((54163695050997065981839037574495406666245760702063837493286242952058454704309014681787204921073401099311539280915668004334842157016322667791205737294269931430747 : Int) * 1156263407117 + (1 : Int) * 1076224658512217787937072774362139485228677104038117306211541547609359605753347627799607195700619493407390512861956007135197419205548807402169595619791993663651840) * (1076224658512217787937072774362139485228677104038117306211541547609359605753347627799607195700619493407390512861956007135197419205548807402169595619791993663651840 : Int) = (54163695051927844082994769081703653193430698797703181156134092722035948357294603672543905150955425955957739955136075148965830527656138115864700291790337913234267 : Int) * 1076224658512217787937072774362139485228677104038117306211541547609359605753347627799607195700619493407390512861956007135197419205548807402169595619791993663651840 * 1156263407117 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogP6) / ((1 : Rat) - (q11EdgeS005G021082F01LogY ^ 2))))) + ((q11EdgeS005G021082F01LogUp - q11EdgeS005G021082F01LogDown) / q11EdgeS005G021082F01LogDown)) = N3.frac (54163695051927844082994769081703653193430698797703181156134092722035948357294603672543905150955425955957739955136075148965830527656138115864700291790337913234267) (1076224658512217787937072774362139485228677104038117306211541547609359605753347627799607195700619493407390512861956007135197419205548807402169595619791993663651840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G021082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1076224658512217787937072774362139485228677104038117306211541547609359605753347627799607195700619493407390512861956007135197419205548807402169595619791993663651840 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (102636781550618914407450940548147152445666990665256243344453959237037621093115580348931045122205685940493632589526749337692014618449097385613402902583312384000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((54163695051927844082994769081703653193430698797703181156134092722035948357294603672543905150955425955957739955136075148965830527656138115864700291790337913234267 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1076224658512217787937072774362139485228677104038117306211541547609359605753347627799607195700619493407390512861956007135197419205548807402169595619791993663651840) * (102636781550618914407450940548147152445666990665256243344453959237037621093115580348931045122205685940493632589526749337692014618449097385613402902583312384000000000000000000000 : Int) = (147450243992385411588634981602587286396601949850899897650762429396073076582217679642037966884734647518498011905073216449117765477267074569068033968887917429922416739388241761899 : Int) * 1076224658512217787937072774362139485228677104038117306211541547609359605753347627799607195700619493407390512861956007135197419205548807402169595619791993663651840 * 250000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogP6) / ((1 : Rat) - (q11EdgeS005G021082F01LogY ^ 2))))) + ((q11EdgeS005G021082F01LogUp - q11EdgeS005G021082F01LogDown) / q11EdgeS005G021082F01LogDown)) + ((q11EdgeS005G021082F01LogK : Rat) * L2.hi)) = N3.frac (147450243992385411588634981602587286396601949850899897650762429396073076582217679642037966884734647518498011905073216449117765477267074569068033968887917429922416739388241761899) (102636781550618914407450940548147152445666990665256243344453959237037621093115580348931045122205685940493632589526749337692014618449097385613402902583312384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (102636781550618914407450940548147152445666990665256243344453959237037621093115580348931045122205685940493632589526749337692014618449097385613402902583312384000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (1579582439536 : Int) * 102636781550618914407450940548147152445666990665256243344453959237037621093115580348931045122205685940493632589526749337692014618449097385613402902583312384000000000000000000000 ≤ (147450243992296645670830600548793526956696307637350814452804921429094870029742536814315027828133972387042098884615547365908197272183331321607644733036210541880713592335516543381 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (147450243992296645670830600548793526956696307637350814452804921429094870029742536814315027828133972387042098884615547365908197272183331321607644733036210541880713592335516543381 : Int) * 1099511627776 < ((1579582439536 : Int)+1) * 102636781550618914407450940548147152445666990665256243344453959237037621093115580348931045122205685940493632589526749337692014618449097385613402902583312384000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogP6) / ((1 : Rat) - (q11EdgeS005G021082F01LogY ^ 2))))) + ((q11EdgeS005G021082F01LogK : Rat) * L2.lo))) = N3.frac (1579582439536) 1099511627776 := root129_rdn_cert (1579582439536 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (102636781550618914407450940548147152445666990665256243344453959237037621093115580348931045122205685940493632589526749337692014618449097385613402902583312384000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((1579582439538 : Int)-1) * 102636781550618914407450940548147152445666990665256243344453959237037621093115580348931045122205685940493632589526749337692014618449097385613402902583312384000000000000000000000 < (147450243992385411588634981602587286396601949850899897650762429396073076582217679642037966884734647518498011905073216449117765477267074569068033968887917429922416739388241761899 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (147450243992385411588634981602587286396601949850899897650762429396073076582217679642037966884734647518498011905073216449117765477267074569068033968887917429922416739388241761899 : Int) * 1099511627776 ≤ (1579582439538 : Int) * 102636781550618914407450940548147152445666990665256243344453959237037621093115580348931045122205685940493632589526749337692014618449097385613402902583312384000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogP6) / ((1 : Rat) - (q11EdgeS005G021082F01LogY ^ 2))))) + ((q11EdgeS005G021082F01LogUp - q11EdgeS005G021082F01LogDown) / q11EdgeS005G021082F01LogDown)) + ((q11EdgeS005G021082F01LogK : Rat) * L2.hi))) = N3.frac (1579582439538) 1099511627776 := root129_rup_cert (1579582439538 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G021082F01LogPositive.lo = N3.frac (98723902471) (68719476736) := by simp only [q11EdgeS005G021082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G021082F01LogPositive.hi = N3.frac (789791219769) (549755813888) := by simp only [q11EdgeS005G021082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1579582439536 : Int) * 68719476736 = (98723902471 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogP6) / ((1 : Rat) - (q11EdgeS005G021082F01LogY ^ 2))))) + ((q11EdgeS005G021082F01LogK : Rat) * L2.lo))) = q11EdgeS005G021082F01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1579582439538 : Int) * 549755813888 = (789791219769 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G021082F01LogY * q11EdgeS005G021082F01LogP6) / ((1 : Rat) - (q11EdgeS005G021082F01LogY ^ 2))))) + ((q11EdgeS005G021082F01LogUp - q11EdgeS005G021082F01LogDown) / q11EdgeS005G021082F01LogDown)) + ((q11EdgeS005G021082F01LogK : Rat) * L2.hi))) = q11EdgeS005G021082F01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G021082F01LogValue : QI := ⟨((98723902471 : Rat) / 68719476736), ((789791219769 : Rat) / 549755813888)⟩
theorem q11EdgeS005G021082F01LogValue_exact : logI q11EdgeS005G021082F01LogArgument = q11EdgeS005G021082F01LogValue := by
  refine q11LogI082_exact q11EdgeS005G021082F01LogArgument q11EdgeS005G021082F01LogK q11EdgeS005G021082F01LogPositive q11EdgeS005G021082F01LogValue q11EdgeS005G021082F01LogK_exact q11EdgeS005G021082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082F01LogArgument = N3.frac (2841306796796488262562256704136107791429168921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (675462408030653980970098047889188498025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 675462408030653980970098047889188498025000000 < (2841306796796488262562256704136107791429168921 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G021082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082F01LogPositive.lo = N3.frac (98723902471) (68719476736) := by simp only [q11EdgeS005G021082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G021082F01LogPositive.hi = N3.frac (789791219769) (549755813888) := by simp only [q11EdgeS005G021082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G021082F01LogValue.lo = N3.frac (98723902471) (68719476736) := by simp only [q11EdgeS005G021082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G021082F01LogValue.hi = N3.frac (789791219769) (549755813888) := by simp only [q11EdgeS005G021082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (98723902471 : Int) * 68719476736 = (98723902471 : Int) * 68719476736 := by decide +kernel
  have hBridge16 : q11EdgeS005G021082F01LogPositive.lo = q11EdgeS005G021082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (789791219769 : Int) * 549755813888 = (789791219769 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G021082F01LogPositive.hi = q11EdgeS005G021082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G021082F01AtanMagnitude : Rat := ((47863842577595348406661 : Rat) / 23459739352850000000000)
def q11EdgeS005G021082F01AtanReduced : Rat := ((23459739352850000000000 : Rat) / 47863842577595348406661)
def q11EdgeS005G021082F01AtanRatio : Rat := ((-944363871895348406661 : Rat) / 119187424508040696813322)
def q11EdgeS005G021082F01AtanDown : Rat := ((-8711817227 : Rat) / 1099511627776)
def q11EdgeS005G021082F01AtanUp : Rat := ((-4355908613 : Rat) / 549755813888)
def q11EdgeS005G021082F01AtanIndex : Nat := 2
theorem q11EdgeS005G021082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G021082F01AtanArgument = q11EdgeS005G021082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G021082F01AtanArgument = N3.frac (47863842577595348406661) (23459739352850000000000) := by simp only [q11EdgeS005G021082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 23459739352850000000000 ≤ (47863842577595348406661 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G021082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G021082F01AtanMagnitude = N3.frac (47863842577595348406661) (23459739352850000000000) := by simp only [q11EdgeS005G021082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (47863842577595348406661 : Int) * 23459739352850000000000 = (47863842577595348406661 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G021082F01AtanArgument = q11EdgeS005G021082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G021082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G021082F01AtanMagnitude = q11EdgeS005G021082F01AtanReduced := by
  have hBridge1 : q11EdgeS005G021082F01AtanMagnitude = N3.frac (47863842577595348406661) (23459739352850000000000) := by simp only [q11EdgeS005G021082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 23459739352850000000000 < (47863842577595348406661 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G021082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (47863842577595348406661 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (47863842577595348406661 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 23459739352850000000000 * (47863842577595348406661 : Int) = (23459739352850000000000 : Int) * 1 * (47863842577595348406661 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G021082F01AtanMagnitude) = N3.frac (23459739352850000000000) (47863842577595348406661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G021082F01AtanReduced = N3.frac (23459739352850000000000) (47863842577595348406661) := by simp only [q11EdgeS005G021082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (47863842577595348406661 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (47863842577595348406661 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (23459739352850000000000 : Int) * 47863842577595348406661 = (23459739352850000000000 : Int) * 47863842577595348406661 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G021082F01AtanMagnitude) = q11EdgeS005G021082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G021082F01AtanIndex_exact : atIdx q11EdgeS005G021082F01AtanReduced = q11EdgeS005G021082F01AtanIndex := by
  have hBridge1 : q11EdgeS005G021082F01AtanReduced = N3.frac (23459739352850000000000) (47863842577595348406661) := by simp only [q11EdgeS005G021082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (47863842577595348406661 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 47863842577595348406661 ≤ (23459739352850000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G021082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (47863842577595348406661 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 47863842577595348406661 ≤ (23459739352850000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G021082F01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (47863842577595348406661 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (23459739352850000000000 : Int) * 8 < (5 : Int) * 47863842577595348406661 := by decide +kernel
  have hBridge37 : q11EdgeS005G021082F01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G021082F01AtanIndex]
theorem q11EdgeS005G021082F01AtanRatio_exact : (q11EdgeS005G021082F01AtanReduced - (q11EdgeS005G021082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G021082F01AtanReduced * ((q11EdgeS005G021082F01AtanIndex : Rat) / 4)) = q11EdgeS005G021082F01AtanRatio := by
  have hBridge1 : q11EdgeS005G021082F01AtanReduced = N3.frac (23459739352850000000000) (47863842577595348406661) := by simp only [q11EdgeS005G021082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G021082F01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G021082F01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G021082F01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G021082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (47863842577595348406661 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (95727685155190696813322 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((23459739352850000000000 : Int) * 2 - (1 : Int) * 47863842577595348406661) * (95727685155190696813322 : Int) = (-944363871895348406661 : Int) * 47863842577595348406661 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G021082F01AtanReduced - ((q11EdgeS005G021082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-944363871895348406661) (95727685155190696813322) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (47863842577595348406661 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (47863842577595348406661 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (23459739352850000000000 : Int) * (1 : Int) * (47863842577595348406661 : Int) = (11729869676425000000000 : Int) * 47863842577595348406661 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082F01AtanReduced * ((q11EdgeS005G021082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (11729869676425000000000) (47863842577595348406661) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (47863842577595348406661 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (47863842577595348406661 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 47863842577595348406661 + (11729869676425000000000 : Int) * 1) * (47863842577595348406661 : Int) = (59593712254020348406661 : Int) * 1 * 47863842577595348406661 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G021082F01AtanReduced * ((q11EdgeS005G021082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (59593712254020348406661) (47863842577595348406661) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (95727685155190696813322 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (47863842577595348406661 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (119187424508040696813322 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (59593712254020348406661 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-944363871895348406661 : Int) * 47863842577595348406661 * (119187424508040696813322 : Int) = (-944363871895348406661 : Int) * 95727685155190696813322 * (59593712254020348406661 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G021082F01AtanReduced - ((q11EdgeS005G021082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G021082F01AtanReduced * ((q11EdgeS005G021082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-944363871895348406661) (119187424508040696813322) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G021082F01AtanRatio = N3.frac (-944363871895348406661) (119187424508040696813322) := by simp only [q11EdgeS005G021082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (119187424508040696813322 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (119187424508040696813322 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-944363871895348406661 : Int) * 119187424508040696813322 = (-944363871895348406661 : Int) * 119187424508040696813322 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G021082F01AtanReduced - ((q11EdgeS005G021082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G021082F01AtanReduced * ((q11EdgeS005G021082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G021082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G021082F01AtanDown_exact : rdn q11EdgeS005G021082F01AtanRatio = q11EdgeS005G021082F01AtanDown := by
  have hBridge1 : q11EdgeS005G021082F01AtanRatio = N3.frac (-944363871895348406661) (119187424508040696813322) := by simp only [q11EdgeS005G021082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (119187424508040696813322 : Nat) := by decide +kernel
  have hInt3 : (-8711817227 : Int) * 119187424508040696813322 ≤ (-944363871895348406661 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-944363871895348406661 : Int) * 1099511627776 < ((-8711817227 : Int)+1) * 119187424508040696813322 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G021082F01AtanRatio) = N3.frac (-8711817227) 1099511627776 := root129_rdn_cert (-8711817227 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G021082F01AtanDown = N3.frac (-8711817227) (1099511627776) := by simp only [q11EdgeS005G021082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-8711817227 : Int) * 1099511627776 = (-8711817227 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G021082F01AtanRatio) = q11EdgeS005G021082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G021082F01AtanUp_exact : rup q11EdgeS005G021082F01AtanRatio = q11EdgeS005G021082F01AtanUp := by
  have hBridge1 : q11EdgeS005G021082F01AtanRatio = N3.frac (-944363871895348406661) (119187424508040696813322) := by simp only [q11EdgeS005G021082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (119187424508040696813322 : Nat) := by decide +kernel
  have hInt3 : ((-8711817226 : Int)-1) * 119187424508040696813322 < (-944363871895348406661 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-944363871895348406661 : Int) * 1099511627776 ≤ (-8711817226 : Int) * 119187424508040696813322 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G021082F01AtanRatio) = N3.frac (-8711817226) 1099511627776 := root129_rup_cert (-8711817226 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G021082F01AtanUp = N3.frac (-4355908613) (549755813888) := by simp only [q11EdgeS005G021082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-8711817226 : Int) * 549755813888 = (-4355908613 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G021082F01AtanRatio) = q11EdgeS005G021082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G021082F01AtanH0 : Rat := ((8947308594850047433431975822952283607011180104432775407734323300178017413121162596916526856846839124975054736068312236365053 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G021082F01AtanH1 : Rat := ((2466972101989196113221456323687187456754279327846781348655837608477425350356738222876438675602419803 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G021082F01AtanH2 : Rat := ((1224370112292844710600003413658107490511512299223999813156139659994648790413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G021082F01AtanH3 : Rat := ((144681597528228557105303598579381245157694859555599 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G021082F01AtanH4 : Rat := ((13297500953926351036042175 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G021082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G021082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G021082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G021082F01AtanP1 : Rat := ((75895759396653969529 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G021082F01AtanP2 : Rat := ((5760166294394789312867026565112860481841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G021082F01AtanP3 : Rat := ((437172195164102806363975050834735869717538508329188271822889 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G021082F01AtanP4 : Rat := ((33179515739081798622571992450285409493855248383075399063586431700691382690749281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G021082F01AtanP5 : Rat := ((2518184543430845694501983564432866185146276776895977171035897355502960927337758318248622335952658649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G021082F01AtanP6 : Rat := ((191119528224600393154527614853848415263724113975739592513139506044742497342486161063551513949235344924964255946984306321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G021082F01AtanH6_exact : hsum (-q11EdgeS005G021082F01AtanDown ^ 2) 6 0 = q11EdgeS005G021082F01AtanH6 := by
  have hBridge1 : q11EdgeS005G021082F01AtanDown = N3.frac (-8711817227) (1099511627776) := by simp only [q11EdgeS005G021082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8711817227 : Int) * (-8711817227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (75895759396653969529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082F01AtanDown * q11EdgeS005G021082F01AtanDown) = N3.frac (75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F01AtanDown ^ 2) = (q11EdgeS005G021082F01AtanDown * q11EdgeS005G021082F01AtanDown) := pow_two q11EdgeS005G021082F01AtanDown
  have hBridge8 : (q11EdgeS005G021082F01AtanDown ^ 2) = N3.frac (75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082F01AtanDown ^ 2)) = N3.frac (-75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G021082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G021082F01AtanH5_exact : hsum (-q11EdgeS005G021082F01AtanDown ^ 2) 5 1 = q11EdgeS005G021082F01AtanH5 := by
  have hBridge1 : q11EdgeS005G021082F01AtanDown = N3.frac (-8711817227) (1099511627776) := by simp only [q11EdgeS005G021082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8711817227 : Int) * (-8711817227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (75895759396653969529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082F01AtanDown * q11EdgeS005G021082F01AtanDown) = N3.frac (75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F01AtanDown ^ 2) = (q11EdgeS005G021082F01AtanDown * q11EdgeS005G021082F01AtanDown) := pow_two q11EdgeS005G021082F01AtanDown
  have hBridge8 : (q11EdgeS005G021082F01AtanDown ^ 2) = N3.frac (75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082F01AtanDown ^ 2)) = N3.frac (-75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-75895759396653969529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G021082F01AtanDown ^ 2)) * q11EdgeS005G021082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G021082F01AtanDown ^ 2)) * q11EdgeS005G021082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G021082F01AtanDown ^ 2)) * q11EdgeS005G021082F01AtanH6)) = q11EdgeS005G021082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082F01AtanDown ^ 2) 5 0 q11EdgeS005G021082F01AtanH6 q11EdgeS005G021082F01AtanH5 q11EdgeS005G021082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b7d595af2134fbbb : q11EdgeS005G021082F01AtanH4 = N3.frac (13297500953926351036042175) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G021082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F01AtanH4_exact : hsum (-q11EdgeS005G021082F01AtanDown ^ 2) 4 2 = q11EdgeS005G021082F01AtanH4 := by
  have hBridge1 : q11EdgeS005G021082F01AtanDown = N3.frac (-8711817227) (1099511627776) := by simp only [q11EdgeS005G021082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8711817227 : Int) * (-8711817227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (75895759396653969529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082F01AtanDown * q11EdgeS005G021082F01AtanDown) = N3.frac (75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F01AtanDown ^ 2) = (q11EdgeS005G021082F01AtanDown * q11EdgeS005G021082F01AtanDown) := pow_two q11EdgeS005G021082F01AtanDown
  have hBridge8 : (q11EdgeS005G021082F01AtanDown ^ 2) = N3.frac (75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082F01AtanDown ^ 2)) = N3.frac (-75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082F01AtanH4 = N3.frac (13297500953926351036042175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b7d595af2134fbbb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-75895759396653969529 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-75895759396653969529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G021082F01AtanDown ^ 2)) * q11EdgeS005G021082F01AtanH5) = N3.frac (-75895759396653969529) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-75895759396653969529 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297500953926351036042175 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G021082F01AtanDown ^ 2)) * q11EdgeS005G021082F01AtanH5)) = N3.frac (13297500953926351036042175) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297500953926351036042175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297500953926351036042175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G021082F01AtanDown ^ 2)) * q11EdgeS005G021082F01AtanH5)) = q11EdgeS005G021082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082F01AtanDown ^ 2) 4 1 q11EdgeS005G021082F01AtanH5 q11EdgeS005G021082F01AtanH4 q11EdgeS005G021082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c2a78dcb2d03384b : q11EdgeS005G021082F01AtanH3 = N3.frac (144681597528228557105303598579381245157694859555599) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G021082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F01AtanH3_exact : hsum (-q11EdgeS005G021082F01AtanDown ^ 2) 3 3 = q11EdgeS005G021082F01AtanH3 := by
  have hBridge1 : q11EdgeS005G021082F01AtanDown = N3.frac (-8711817227) (1099511627776) := by simp only [q11EdgeS005G021082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8711817227 : Int) * (-8711817227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (75895759396653969529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082F01AtanDown * q11EdgeS005G021082F01AtanDown) = N3.frac (75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F01AtanDown ^ 2) = (q11EdgeS005G021082F01AtanDown * q11EdgeS005G021082F01AtanDown) := pow_two q11EdgeS005G021082F01AtanDown
  have hBridge8 : (q11EdgeS005G021082F01AtanDown ^ 2) = N3.frac (75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082F01AtanDown ^ 2)) = N3.frac (-75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082F01AtanH3 = N3.frac (144681597528228557105303598579381245157694859555599) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c2a78dcb2d03384b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082F01AtanH4 = N3.frac (13297500953926351036042175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b7d595af2134fbbb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-75895759396653969529 : Int) * (13297500953926351036042175 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1009223932975970980171408504396255463208885575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082F01AtanDown ^ 2)) * q11EdgeS005G021082F01AtanH4) = N3.frac (-1009223932975970980171408504396255463208885575) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1009223932975970980171408504396255463208885575 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144681597528228557105303598579381245157694859555599 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G021082F01AtanDown ^ 2)) * q11EdgeS005G021082F01AtanH4)) = N3.frac (144681597528228557105303598579381245157694859555599) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144681597528228557105303598579381245157694859555599 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144681597528228557105303598579381245157694859555599 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G021082F01AtanDown ^ 2)) * q11EdgeS005G021082F01AtanH4)) = q11EdgeS005G021082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082F01AtanDown ^ 2) 3 2 q11EdgeS005G021082F01AtanH4 q11EdgeS005G021082F01AtanH3 q11EdgeS005G021082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8bf6d82b82ec42f1 : q11EdgeS005G021082F01AtanH2 = N3.frac (1224370112292844710600003413658107490511512299223999813156139659994648790413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G021082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F01AtanH2_exact : hsum (-q11EdgeS005G021082F01AtanDown ^ 2) 2 4 = q11EdgeS005G021082F01AtanH2 := by
  have hBridge1 : q11EdgeS005G021082F01AtanDown = N3.frac (-8711817227) (1099511627776) := by simp only [q11EdgeS005G021082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8711817227 : Int) * (-8711817227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (75895759396653969529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082F01AtanDown * q11EdgeS005G021082F01AtanDown) = N3.frac (75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F01AtanDown ^ 2) = (q11EdgeS005G021082F01AtanDown * q11EdgeS005G021082F01AtanDown) := pow_two q11EdgeS005G021082F01AtanDown
  have hBridge8 : (q11EdgeS005G021082F01AtanDown ^ 2) = N3.frac (75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082F01AtanDown ^ 2)) = N3.frac (-75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082F01AtanH2 = N3.frac (1224370112292844710600003413658107490511512299223999813156139659994648790413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8bf6d82b82ec42f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082F01AtanH3 = N3.frac (144681597528228557105303598579381245157694859555599) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c2a78dcb2d03384b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-75895759396653969529 : Int) * (144681597528228557105303598579381245157694859555599 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-10980719715125960244350871347008191386808262160824964426687500227342871 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082F01AtanDown ^ 2)) * q11EdgeS005G021082F01AtanH3) = N3.frac (-10980719715125960244350871347008191386808262160824964426687500227342871) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-10980719715125960244350871347008191386808262160824964426687500227342871 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224370112292844710600003413658107490511512299223999813156139659994648790413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G021082F01AtanDown ^ 2)) * q11EdgeS005G021082F01AtanH3)) = N3.frac (1224370112292844710600003413658107490511512299223999813156139659994648790413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224370112292844710600003413658107490511512299223999813156139659994648790413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224370112292844710600003413658107490511512299223999813156139659994648790413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G021082F01AtanDown ^ 2)) * q11EdgeS005G021082F01AtanH3)) = q11EdgeS005G021082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082F01AtanDown ^ 2) 2 3 q11EdgeS005G021082F01AtanH3 q11EdgeS005G021082F01AtanH2 q11EdgeS005G021082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_777ed886431efce5 : q11EdgeS005G021082F01AtanH1 = N3.frac (2466972101989196113221456323687187456754279327846781348655837608477425350356738222876438675602419803) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G021082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F01AtanH1_exact : hsum (-q11EdgeS005G021082F01AtanDown ^ 2) 1 5 = q11EdgeS005G021082F01AtanH1 := by
  have hBridge1 : q11EdgeS005G021082F01AtanDown = N3.frac (-8711817227) (1099511627776) := by simp only [q11EdgeS005G021082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8711817227 : Int) * (-8711817227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (75895759396653969529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082F01AtanDown * q11EdgeS005G021082F01AtanDown) = N3.frac (75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F01AtanDown ^ 2) = (q11EdgeS005G021082F01AtanDown * q11EdgeS005G021082F01AtanDown) := pow_two q11EdgeS005G021082F01AtanDown
  have hBridge8 : (q11EdgeS005G021082F01AtanDown ^ 2) = N3.frac (75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082F01AtanDown ^ 2)) = N3.frac (-75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082F01AtanH1 = N3.frac (2466972101989196113221456323687187456754279327846781348655837608477425350356738222876438675602419803) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_777ed886431efce5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082F01AtanH2 = N3.frac (1224370112292844710600003413658107490511512299223999813156139659994648790413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8bf6d82b82ec42f1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-75895759396653969529 : Int) * (1224370112292844710600003413658107490511512299223999813156139659994648790413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-92924499455031944793746938645235611844395475152600632995448557238432919901612400082534809325477 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082F01AtanDown ^ 2)) * q11EdgeS005G021082F01AtanH2) = N3.frac (-92924499455031944793746938645235611844395475152600632995448557238432919901612400082534809325477) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-92924499455031944793746938645235611844395475152600632995448557238432919901612400082534809325477 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466972101989196113221456323687187456754279327846781348655837608477425350356738222876438675602419803 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G021082F01AtanDown ^ 2)) * q11EdgeS005G021082F01AtanH2)) = N3.frac (2466972101989196113221456323687187456754279327846781348655837608477425350356738222876438675602419803) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466972101989196113221456323687187456754279327846781348655837608477425350356738222876438675602419803 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466972101989196113221456323687187456754279327846781348655837608477425350356738222876438675602419803 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G021082F01AtanDown ^ 2)) * q11EdgeS005G021082F01AtanH2)) = q11EdgeS005G021082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082F01AtanDown ^ 2) 1 4 q11EdgeS005G021082F01AtanH2 q11EdgeS005G021082F01AtanH1 q11EdgeS005G021082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b7a6cd36a8da563c : q11EdgeS005G021082F01AtanH0 = N3.frac (8947308594850047433431975822952283607011180104432775407734323300178017413121162596916526856846839124975054736068312236365053) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G021082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F01AtanH0_exact : hsum (-q11EdgeS005G021082F01AtanDown ^ 2) 0 6 = q11EdgeS005G021082F01AtanH0 := by
  have hBridge1 : q11EdgeS005G021082F01AtanDown = N3.frac (-8711817227) (1099511627776) := by simp only [q11EdgeS005G021082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8711817227 : Int) * (-8711817227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (75895759396653969529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082F01AtanDown * q11EdgeS005G021082F01AtanDown) = N3.frac (75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F01AtanDown ^ 2) = (q11EdgeS005G021082F01AtanDown * q11EdgeS005G021082F01AtanDown) := pow_two q11EdgeS005G021082F01AtanDown
  have hBridge8 : (q11EdgeS005G021082F01AtanDown ^ 2) = N3.frac (75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082F01AtanDown ^ 2)) = N3.frac (-75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082F01AtanH0 = N3.frac (8947308594850047433431975822952283607011180104432775407734323300178017413121162596916526856846839124975054736068312236365053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b7a6cd36a8da563c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082F01AtanH1 = N3.frac (2466972101989196113221456323687187456754279327846781348655837608477425350356738222876438675602419803) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_777ed886431efce5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-75895759396653969529 : Int) * (2466972101989196113221456323687187456754279327846781348655837608477425350356738222876438675602419803 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-187232721090829725784108038152537541250467720484064223911370235326597167192142475194292268838460950349754817257828182787 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082F01AtanDown ^ 2)) * q11EdgeS005G021082F01AtanH1) = N3.frac (-187232721090829725784108038152537541250467720484064223911370235326597167192142475194292268838460950349754817257828182787) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-187232721090829725784108038152537541250467720484064223911370235326597167192142475194292268838460950349754817257828182787 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947308594850047433431975822952283607011180104432775407734323300178017413121162596916526856846839124975054736068312236365053 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G021082F01AtanDown ^ 2)) * q11EdgeS005G021082F01AtanH1)) = N3.frac (8947308594850047433431975822952283607011180104432775407734323300178017413121162596916526856846839124975054736068312236365053) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947308594850047433431975822952283607011180104432775407734323300178017413121162596916526856846839124975054736068312236365053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947308594850047433431975822952283607011180104432775407734323300178017413121162596916526856846839124975054736068312236365053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G021082F01AtanDown ^ 2)) * q11EdgeS005G021082F01AtanH1)) = q11EdgeS005G021082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082F01AtanDown ^ 2) 0 5 q11EdgeS005G021082F01AtanH1 q11EdgeS005G021082F01AtanH0 q11EdgeS005G021082F01AtanH1_exact hBridge33
theorem q11EdgeS005G021082F01AtanP0_exact : (q11EdgeS005G021082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G021082F01AtanP0 := by
  have hBridge1 : q11EdgeS005G021082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G021082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bf85500d5c56bcad : q11EdgeS005G021082F01AtanP1 = N3.frac (75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G021082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F01AtanP1_exact : (q11EdgeS005G021082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G021082F01AtanP1 := by
  have hBridge1 : q11EdgeS005G021082F01AtanP1 = N3.frac (75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bf85500d5c56bcad
  have hBridge2 : q11EdgeS005G021082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082F01AtanDown = N3.frac (-8711817227) (1099511627776) := by simp only [q11EdgeS005G021082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8711817227 : Int) * (-8711817227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (75895759396653969529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082F01AtanDown * q11EdgeS005G021082F01AtanDown) = N3.frac (75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F01AtanDown ^ 2) = (q11EdgeS005G021082F01AtanDown * q11EdgeS005G021082F01AtanDown) := pow_two q11EdgeS005G021082F01AtanDown
  have hBridge10 : (q11EdgeS005G021082F01AtanDown ^ 2) = N3.frac (75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (75895759396653969529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (75895759396653969529 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082F01AtanP0 * (q11EdgeS005G021082F01AtanDown ^ 2)) = N3.frac (75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75895759396653969529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (75895759396653969529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082F01AtanP0 * (q11EdgeS005G021082F01AtanDown ^ 2)) = q11EdgeS005G021082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F01AtanDown ^ 2) 0 q11EdgeS005G021082F01AtanP0 q11EdgeS005G021082F01AtanP1 q11EdgeS005G021082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_831220643a21e034 : q11EdgeS005G021082F01AtanP2 = N3.frac (5760166294394789312867026565112860481841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G021082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F01AtanP2_exact : (q11EdgeS005G021082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G021082F01AtanP2 := by
  have hBridge1 : q11EdgeS005G021082F01AtanP2 = N3.frac (5760166294394789312867026565112860481841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_831220643a21e034
  have hBridge2 : q11EdgeS005G021082F01AtanP1 = N3.frac (75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bf85500d5c56bcad
  have hBridge3 : q11EdgeS005G021082F01AtanDown = N3.frac (-8711817227) (1099511627776) := by simp only [q11EdgeS005G021082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8711817227 : Int) * (-8711817227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (75895759396653969529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082F01AtanDown * q11EdgeS005G021082F01AtanDown) = N3.frac (75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F01AtanDown ^ 2) = (q11EdgeS005G021082F01AtanDown * q11EdgeS005G021082F01AtanDown) := pow_two q11EdgeS005G021082F01AtanDown
  have hBridge10 : (q11EdgeS005G021082F01AtanDown ^ 2) = N3.frac (75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (75895759396653969529 : Int) * (75895759396653969529 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (5760166294394789312867026565112860481841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082F01AtanP1 * (q11EdgeS005G021082F01AtanDown ^ 2)) = N3.frac (5760166294394789312867026565112860481841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5760166294394789312867026565112860481841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (5760166294394789312867026565112860481841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082F01AtanP1 * (q11EdgeS005G021082F01AtanDown ^ 2)) = q11EdgeS005G021082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F01AtanDown ^ 2) 1 q11EdgeS005G021082F01AtanP1 q11EdgeS005G021082F01AtanP2 q11EdgeS005G021082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a8cc5a8827bbff07 : q11EdgeS005G021082F01AtanP3 = N3.frac (437172195164102806363975050834735869717538508329188271822889) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G021082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F01AtanP3_exact : (q11EdgeS005G021082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G021082F01AtanP3 := by
  have hBridge1 : q11EdgeS005G021082F01AtanP3 = N3.frac (437172195164102806363975050834735869717538508329188271822889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a8cc5a8827bbff07
  have hBridge2 : q11EdgeS005G021082F01AtanP2 = N3.frac (5760166294394789312867026565112860481841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_831220643a21e034
  have hBridge3 : q11EdgeS005G021082F01AtanDown = N3.frac (-8711817227) (1099511627776) := by simp only [q11EdgeS005G021082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8711817227 : Int) * (-8711817227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (75895759396653969529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082F01AtanDown * q11EdgeS005G021082F01AtanDown) = N3.frac (75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F01AtanDown ^ 2) = (q11EdgeS005G021082F01AtanDown * q11EdgeS005G021082F01AtanDown) := pow_two q11EdgeS005G021082F01AtanDown
  have hBridge10 : (q11EdgeS005G021082F01AtanDown ^ 2) = N3.frac (75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5760166294394789312867026565112860481841 : Int) * (75895759396653969529 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (437172195164102806363975050834735869717538508329188271822889 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082F01AtanP2 * (q11EdgeS005G021082F01AtanDown ^ 2)) = N3.frac (437172195164102806363975050834735869717538508329188271822889) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (437172195164102806363975050834735869717538508329188271822889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (437172195164102806363975050834735869717538508329188271822889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082F01AtanP2 * (q11EdgeS005G021082F01AtanDown ^ 2)) = q11EdgeS005G021082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F01AtanDown ^ 2) 2 q11EdgeS005G021082F01AtanP2 q11EdgeS005G021082F01AtanP3 q11EdgeS005G021082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_aedd8fc77e9e8777 : q11EdgeS005G021082F01AtanP4 = N3.frac (33179515739081798622571992450285409493855248383075399063586431700691382690749281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G021082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F01AtanP4_exact : (q11EdgeS005G021082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G021082F01AtanP4 := by
  have hBridge1 : q11EdgeS005G021082F01AtanP4 = N3.frac (33179515739081798622571992450285409493855248383075399063586431700691382690749281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_aedd8fc77e9e8777
  have hBridge2 : q11EdgeS005G021082F01AtanP3 = N3.frac (437172195164102806363975050834735869717538508329188271822889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a8cc5a8827bbff07
  have hBridge3 : q11EdgeS005G021082F01AtanDown = N3.frac (-8711817227) (1099511627776) := by simp only [q11EdgeS005G021082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8711817227 : Int) * (-8711817227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (75895759396653969529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082F01AtanDown * q11EdgeS005G021082F01AtanDown) = N3.frac (75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F01AtanDown ^ 2) = (q11EdgeS005G021082F01AtanDown * q11EdgeS005G021082F01AtanDown) := pow_two q11EdgeS005G021082F01AtanDown
  have hBridge10 : (q11EdgeS005G021082F01AtanDown ^ 2) = N3.frac (75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (437172195164102806363975050834735869717538508329188271822889 : Int) * (75895759396653969529 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (33179515739081798622571992450285409493855248383075399063586431700691382690749281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082F01AtanP3 * (q11EdgeS005G021082F01AtanDown ^ 2)) = N3.frac (33179515739081798622571992450285409493855248383075399063586431700691382690749281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33179515739081798622571992450285409493855248383075399063586431700691382690749281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (33179515739081798622571992450285409493855248383075399063586431700691382690749281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082F01AtanP3 * (q11EdgeS005G021082F01AtanDown ^ 2)) = q11EdgeS005G021082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F01AtanDown ^ 2) 3 q11EdgeS005G021082F01AtanP3 q11EdgeS005G021082F01AtanP4 q11EdgeS005G021082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f53d676068edf7ee : q11EdgeS005G021082F01AtanP5 = N3.frac (2518184543430845694501983564432866185146276776895977171035897355502960927337758318248622335952658649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G021082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F01AtanP5_exact : (q11EdgeS005G021082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G021082F01AtanP5 := by
  have hBridge1 : q11EdgeS005G021082F01AtanP5 = N3.frac (2518184543430845694501983564432866185146276776895977171035897355502960927337758318248622335952658649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f53d676068edf7ee
  have hBridge2 : q11EdgeS005G021082F01AtanP4 = N3.frac (33179515739081798622571992450285409493855248383075399063586431700691382690749281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_aedd8fc77e9e8777
  have hBridge3 : q11EdgeS005G021082F01AtanDown = N3.frac (-8711817227) (1099511627776) := by simp only [q11EdgeS005G021082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8711817227 : Int) * (-8711817227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (75895759396653969529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082F01AtanDown * q11EdgeS005G021082F01AtanDown) = N3.frac (75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F01AtanDown ^ 2) = (q11EdgeS005G021082F01AtanDown * q11EdgeS005G021082F01AtanDown) := pow_two q11EdgeS005G021082F01AtanDown
  have hBridge10 : (q11EdgeS005G021082F01AtanDown ^ 2) = N3.frac (75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33179515739081798622571992450285409493855248383075399063586431700691382690749281 : Int) * (75895759396653969529 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2518184543430845694501983564432866185146276776895977171035897355502960927337758318248622335952658649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082F01AtanP4 * (q11EdgeS005G021082F01AtanDown ^ 2)) = N3.frac (2518184543430845694501983564432866185146276776895977171035897355502960927337758318248622335952658649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2518184543430845694501983564432866185146276776895977171035897355502960927337758318248622335952658649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2518184543430845694501983564432866185146276776895977171035897355502960927337758318248622335952658649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082F01AtanP4 * (q11EdgeS005G021082F01AtanDown ^ 2)) = q11EdgeS005G021082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F01AtanDown ^ 2) 4 q11EdgeS005G021082F01AtanP4 q11EdgeS005G021082F01AtanP5 q11EdgeS005G021082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f895586de0506dc5 : q11EdgeS005G021082F01AtanP6 = N3.frac (191119528224600393154527614853848415263724113975739592513139506044742497342486161063551513949235344924964255946984306321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G021082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F01AtanP6_exact : (q11EdgeS005G021082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G021082F01AtanP6 := by
  have hBridge1 : q11EdgeS005G021082F01AtanP6 = N3.frac (191119528224600393154527614853848415263724113975739592513139506044742497342486161063551513949235344924964255946984306321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f895586de0506dc5
  have hBridge2 : q11EdgeS005G021082F01AtanP5 = N3.frac (2518184543430845694501983564432866185146276776895977171035897355502960927337758318248622335952658649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f53d676068edf7ee
  have hBridge3 : q11EdgeS005G021082F01AtanDown = N3.frac (-8711817227) (1099511627776) := by simp only [q11EdgeS005G021082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8711817227 : Int) * (-8711817227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (75895759396653969529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082F01AtanDown * q11EdgeS005G021082F01AtanDown) = N3.frac (75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F01AtanDown ^ 2) = (q11EdgeS005G021082F01AtanDown * q11EdgeS005G021082F01AtanDown) := pow_two q11EdgeS005G021082F01AtanDown
  have hBridge10 : (q11EdgeS005G021082F01AtanDown ^ 2) = N3.frac (75895759396653969529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2518184543430845694501983564432866185146276776895977171035897355502960927337758318248622335952658649 : Int) * (75895759396653969529 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (191119528224600393154527614853848415263724113975739592513139506044742497342486161063551513949235344924964255946984306321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082F01AtanP5 * (q11EdgeS005G021082F01AtanDown ^ 2)) = N3.frac (191119528224600393154527614853848415263724113975739592513139506044742497342486161063551513949235344924964255946984306321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (191119528224600393154527614853848415263724113975739592513139506044742497342486161063551513949235344924964255946984306321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (191119528224600393154527614853848415263724113975739592513139506044742497342486161063551513949235344924964255946984306321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082F01AtanP5 * (q11EdgeS005G021082F01AtanDown ^ 2)) = q11EdgeS005G021082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F01AtanDown ^ 2) 5 q11EdgeS005G021082F01AtanP5 q11EdgeS005G021082F01AtanP6 q11EdgeS005G021082F01AtanP5_exact hBridge19
def q11EdgeS005G021082F01AtanSeries : QI := ⟨((-1225022815570084913814768093987296542718457993417246627762566999828748175726181666786527102270544441437099309475165778324597610358141987744623391297453586792083 : Rat) / (45045 * 2 ^ 520)), ((-1225022815429465750365784212386273594568342855371916245878547834744048364217380476906422979691257087612604800883836457509820428965303486365196556439717498175853 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G021082F01AtanShifted : QI := ⟨((6719651148202295738736075029834679882375141933569634512653208200635825936750549427042132046043986948385511793575581757717620613389229061461987729901607025815140091027864757213 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1343930229643141245441680572352230215623278871157451092682237137671113883631388266625231114235945847438073902181648618752181451046340859461216361494551364779240838231058689031 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G021082F01AtanPositive : QI := ⟨((3288344366048958140552913153220849475762607691628934218895319327663409547205552063896490075304031622859261463017922000129864392045605559620204392901171624049456145715370513401 : Rat) / (859165191650390625 * 2 ^ 520)), ((16441721830258201191310618537997059429821662945309091647140373446518796144155289655404419075085424685763523483076681513072039447413766005644421137737562622093388420466912975907 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G021082F01AtanValue : QI := ⟨((153254315477 : Rat) / 137438953472), ((613017261909 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_e19027f1baa34c5d : q11EdgeS005G021082F01AtanSeries.lo = N3.frac (-1225022815570084913814768093987296542718457993417246627762566999828748175726181666786527102270544441437099309475165778324597610358141987744623391297453586792083) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_847419d7bfe70643 : q11EdgeS005G021082F01AtanSeries.hi = N3.frac (-1225022815429465750365784212386273594568342855371916245878547834744048364217380476906422979691257087612604800883836457509820428965303486365196556439717498175853) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F01AtanSeries_exact : atser q11EdgeS005G021082F01AtanRatio = q11EdgeS005G021082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G021082F01AtanRatio q11EdgeS005G021082F01AtanDown q11EdgeS005G021082F01AtanUp q11EdgeS005G021082F01AtanH0 q11EdgeS005G021082F01AtanP6 q11EdgeS005G021082F01AtanSeries
    q11EdgeS005G021082F01AtanDown_exact q11EdgeS005G021082F01AtanUp_exact q11EdgeS005G021082F01AtanH0_exact q11EdgeS005G021082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082F01AtanDown = N3.frac (-8711817227) (1099511627776) := by simp only [q11EdgeS005G021082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G021082F01AtanUp = N3.frac (-4355908613) (549755813888) := by simp only [q11EdgeS005G021082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G021082F01AtanH0 = N3.frac (8947308594850047433431975822952283607011180104432775407734323300178017413121162596916526856846839124975054736068312236365053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b7a6cd36a8da563c
  have hBridge7 : q11EdgeS005G021082F01AtanP6 = N3.frac (191119528224600393154527614853848415263724113975739592513139506044742497342486161063551513949235344924964255946984306321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f895586de0506dc5
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-8711817227 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G021082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-8711817227 : Int) * (8947308594850047433431975822952283607011180104432775407734323300178017413121162596916526856846839124975054736068312236365053 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-77947317151899806712339822707043206326549696815397111860521826765678344266334920150085455752486455989455287794947860789579964586168031 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G021082F01AtanDown * q11EdgeS005G021082F01AtanH0) = N3.frac (-77947317151899806712339822707043206326549696815397111860521826765678344266334920150085455752486455989455287794947860789579964586168031) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G021082F01AtanDown) = N3.frac (8711817227) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-8711817227) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (8711817227 : Int) * (191119528224600393154527614853848415263724113975739592513139506044742497342486161063551513949235344924964255946984306321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1664998398403186430274586548130977711341161484309159642121928972614858321127272656962544721024879281394590627318175078505932791867 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G021082F01AtanDown) * q11EdgeS005G021082F01AtanP6) = N3.frac (1664998398403186430274586548130977711341161484309159642121928972614858321127272656962544721024879281394590627318175078505932791867) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1664998398403186430274586548130977711341161484309159642121928972614858321127272656962544721024879281394590627318175078505932791867 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1664998398403186430274586548130977711341161484309159642121928972614858321127272656962544721024879281394590627318175078505932791867 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G021082F01AtanDown) * q11EdgeS005G021082F01AtanP6) / (13 : Rat)) = N3.frac (1664998398403186430274586548130977711341161484309159642121928972614858321127272656962544721024879281394590627318175078505932791867) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-77947317151899806712339822707043206326549696815397111860521826765678344266334920150085455752486455989455287794947860789579964586168031 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1664998398403186430274586548130977711341161484309159642121928972614858321127272656962544721024879281394590627318175078505932791867 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-1225022815570084913814768093987296542718457993417246627762566999828748175726181666786527102270544441437099309475165778324597610358141987744623391297453586792083 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G021082F01AtanDown * q11EdgeS005G021082F01AtanH0) - (((-q11EdgeS005G021082F01AtanDown) * q11EdgeS005G021082F01AtanP6) / (13 : Rat))) = N3.frac (-1225022815570084913814768093987296542718457993417246627762566999828748175726181666786527102270544441437099309475165778324597610358141987744623391297453586792083) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-77947317151899806712339822707043206326549696815397111860521826765678344266334920150085455752486455989455287794947860789579964586168031 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1664998398403186430274586548130977711341161484309159642121928972614858321127272656962544721024879281394590627318175078505932791867 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-1225022815570084913814768082448857641784376031614361849214891460234499089463705346881559322049576276025099796724730861622184190293628940429670097251339339153773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G021082F01AtanDown * q11EdgeS005G021082F01AtanH0) + (((-q11EdgeS005G021082F01AtanDown) * q11EdgeS005G021082F01AtanP6) / (13 : Rat))) = N3.frac (-1225022815570084913814768082448857641784376031614361849214891460234499089463705346881559322049576276025099796724730861622184190293628940429670097251339339153773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-4355908613 : Int) * 1099511627776 - (-8711817227 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G021082F01AtanUp - q11EdgeS005G021082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1225022815570084913814768082448857641784376031614361849214891460234499089463705346881559322049576276025099796724730861622184190293628940429670097251339339153773 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-1225022815429465750365784212386273594568342855371916245878547834744048364217380476906422979691257087612604800883836457509820428965303486365196556439717498175853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G021082F01AtanDown * q11EdgeS005G021082F01AtanH0) + (((-q11EdgeS005G021082F01AtanDown) * q11EdgeS005G021082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G021082F01AtanUp - q11EdgeS005G021082F01AtanDown)) = N3.frac (-1225022815429465750365784212386273594568342855371916245878547834744048364217380476906422979691257087612604800883836457509820428965303486365196556439717498175853) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G021082F01AtanSeries.lo = N3.frac (-1225022815570084913814768093987296542718457993417246627762566999828748175726181666786527102270544441437099309475165778324597610358141987744623391297453586792083) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e19027f1baa34c5d
  have hBridge53 : q11EdgeS005G021082F01AtanSeries.hi = N3.frac (-1225022815429465750365784212386273594568342855371916245878547834744048364217380476906422979691257087612604800883836457509820428965303486365196556439717498175853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_847419d7bfe70643
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1225022815570084913814768093987296542718457993417246627762566999828748175726181666786527102270544441437099309475165778324597610358141987744623391297453586792083 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-1225022815570084913814768093987296542718457993417246627762566999828748175726181666786527102270544441437099309475165778324597610358141987744623391297453586792083 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G021082F01AtanDown * q11EdgeS005G021082F01AtanH0) - (((-q11EdgeS005G021082F01AtanDown) * q11EdgeS005G021082F01AtanP6) / (13 : Rat))) = q11EdgeS005G021082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1225022815429465750365784212386273594568342855371916245878547834744048364217380476906422979691257087612604800883836457509820428965303486365196556439717498175853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-1225022815429465750365784212386273594568342855371916245878547834744048364217380476906422979691257087612604800883836457509820428965303486365196556439717498175853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G021082F01AtanDown * q11EdgeS005G021082F01AtanH0) + (((-q11EdgeS005G021082F01AtanDown) * q11EdgeS005G021082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G021082F01AtanUp - q11EdgeS005G021082F01AtanDown)) = q11EdgeS005G021082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_2da0794c7c60c330 : q11EdgeS005G021082F01AtanShifted.lo = N3.frac (6719651148202295738736075029834679882375141933569634512653208200635825936750549427042132046043986948385511793575581757717620613389229061461987729901607025815140091027864757213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9f93fb2526922857 : q11EdgeS005G021082F01AtanShifted.hi = N3.frac (1343930229643141245441680572352230215623278871157451092682237137671113883631388266625231114235945847438073902181648618752181451046340859461216361494551364779240838231058689031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F01AtanShifted_exact : atanS q11EdgeS005G021082F01AtanReduced = q11EdgeS005G021082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G021082F01AtanReduced q11EdgeS005G021082F01AtanRatio q11EdgeS005G021082F01AtanIndex q11EdgeS005G021082F01AtanSeries q11EdgeS005G021082F01AtanShifted
    q11EdgeS005G021082F01AtanIndex_exact q11EdgeS005G021082F01AtanRatio_exact q11EdgeS005G021082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G021082F01AtanSeries.lo = N3.frac (-1225022815570084913814768093987296542718457993417246627762566999828748175726181666786527102270544441437099309475165778324597610358141987744623391297453586792083) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e19027f1baa34c5d
  have hBridge9 : q11EdgeS005G021082F01AtanSeries.hi = N3.frac (-1225022815429465750365784212386273594568342855371916245878547834744048364217380476906422979691257087612604800883836457509820428965303486365196556439717498175853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_847419d7bfe70643
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-1225022815570084913814768093987296542718457993417246627762566999828748175726181666786527102270544441437099309475165778324597610358141987744623391297453586792083 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6719651148202295738736075029834679882375141933569634512653208200635825936750549427042132046043986948385511793575581757717620613389229061461987729901607025815140091027864757213 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G021082F01AtanSeries.lo) = N3.frac (6719651148202295738736075029834679882375141933569634512653208200635825936750549427042132046043986948385511793575581757717620613389229061461987729901607025815140091027864757213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-1225022815429465750365784212386273594568342855371916245878547834744048364217380476906422979691257087612604800883836457509820428965303486365196556439717498175853 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1343930229643141245441680572352230215623278871157451092682237137671113883631388266625231114235945847438073902181648618752181451046340859461216361494551364779240838231058689031 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G021082F01AtanSeries.hi) = N3.frac (1343930229643141245441680572352230215623278871157451092682237137671113883631388266625231114235945847438073902181648618752181451046340859461216361494551364779240838231058689031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G021082F01AtanShifted.lo = N3.frac (6719651148202295738736075029834679882375141933569634512653208200635825936750549427042132046043986948385511793575581757717620613389229061461987729901607025815140091027864757213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2da0794c7c60c330
  have hBridge21 : q11EdgeS005G021082F01AtanShifted.hi = N3.frac (1343930229643141245441680572352230215623278871157451092682237137671113883631388266625231114235945847438073902181648618752181451046340859461216361494551364779240838231058689031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f93fb2526922857
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6719651148202295738736075029834679882375141933569634512653208200635825936750549427042132046043986948385511793575581757717620613389229061461987729901607025815140091027864757213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6719651148202295738736075029834679882375141933569634512653208200635825936750549427042132046043986948385511793575581757717620613389229061461987729901607025815140091027864757213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G021082F01AtanSeries.lo) = q11EdgeS005G021082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1343930229643141245441680572352230215623278871157451092682237137671113883631388266625231114235945847438073902181648618752181451046340859461216361494551364779240838231058689031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1343930229643141245441680572352230215623278871157451092682237137671113883631388266625231114235945847438073902181648618752181451046340859461216361494551364779240838231058689031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G021082F01AtanSeries.hi) = q11EdgeS005G021082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G021082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_cc75b748e1bdb29f : q11EdgeS005G021082F01AtanPositive.lo = N3.frac (3288344366048958140552913153220849475762607691628934218895319327663409547205552063896490075304031622859261463017922000129864392045605559620204392901171624049456145715370513401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_81c0685ca0c2512c : q11EdgeS005G021082F01AtanPositive.hi = N3.frac (16441721830258201191310618537997059429821662945309091647140373446518796144155289655404419075085424685763523483076681513072039447413766005644421137737562622093388420466912975907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F01AtanPositive_exact : atanP q11EdgeS005G021082F01AtanMagnitude = q11EdgeS005G021082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G021082F01AtanMagnitude q11EdgeS005G021082F01AtanReduced q11EdgeS005G021082F01AtanShifted q11EdgeS005G021082F01AtanPositive
    q11EdgeS005G021082F01AtanReduced_exact q11EdgeS005G021082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082F01AtanMagnitude = N3.frac (47863842577595348406661) (23459739352850000000000) := by simp only [q11EdgeS005G021082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 23459739352850000000000 < (47863842577595348406661 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G021082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G021082F01AtanShifted.lo = N3.frac (6719651148202295738736075029834679882375141933569634512653208200635825936750549427042132046043986948385511793575581757717620613389229061461987729901607025815140091027864757213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2da0794c7c60c330
  have hBridge24 : q11EdgeS005G021082F01AtanShifted.hi = N3.frac (1343930229643141245441680572352230215623278871157451092682237137671113883631388266625231114235945847438073902181648618752181451046340859461216361494551364779240838231058689031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f93fb2526922857
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1343930229643141245441680572352230215623278871157451092682237137671113883631388266625231114235945847438073902181648618752181451046340859461216361494551364779240838231058689031 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3288344366048958140552913153220849475762607691628934218895319327663409547205552063896490075304031622859261463017922000129864392045605559620204392901171624049456145715370513401 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G021082F01AtanShifted.hi) = N3.frac (3288344366048958140552913153220849475762607691628934218895319327663409547205552063896490075304031622859261463017922000129864392045605559620204392901171624049456145715370513401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (6719651148202295738736075029834679882375141933569634512653208200635825936750549427042132046043986948385511793575581757717620613389229061461987729901607025815140091027864757213 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (16441721830258201191310618537997059429821662945309091647140373446518796144155289655404419075085424685763523483076681513072039447413766005644421137737562622093388420466912975907 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G021082F01AtanShifted.lo) = N3.frac (16441721830258201191310618537997059429821662945309091647140373446518796144155289655404419075085424685763523483076681513072039447413766005644421137737562622093388420466912975907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G021082F01AtanPositive.lo = N3.frac (3288344366048958140552913153220849475762607691628934218895319327663409547205552063896490075304031622859261463017922000129864392045605559620204392901171624049456145715370513401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc75b748e1bdb29f
  have hBridge46 : q11EdgeS005G021082F01AtanPositive.hi = N3.frac (16441721830258201191310618537997059429821662945309091647140373446518796144155289655404419075085424685763523483076681513072039447413766005644421137737562622093388420466912975907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81c0685ca0c2512c
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3288344366048958140552913153220849475762607691628934218895319327663409547205552063896490075304031622859261463017922000129864392045605559620204392901171624049456145715370513401 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3288344366048958140552913153220849475762607691628934218895319327663409547205552063896490075304031622859261463017922000129864392045605559620204392901171624049456145715370513401 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G021082F01AtanShifted.hi) = q11EdgeS005G021082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (16441721830258201191310618537997059429821662945309091647140373446518796144155289655404419075085424685763523483076681513072039447413766005644421137737562622093388420466912975907 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (16441721830258201191310618537997059429821662945309091647140373446518796144155289655404419075085424685763523483076681513072039447413766005644421137737562622093388420466912975907 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G021082F01AtanShifted.lo) = q11EdgeS005G021082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G021082F01AtanValue_exact : atanI q11EdgeS005G021082F01AtanArgument = q11EdgeS005G021082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G021082F01AtanArgument q11EdgeS005G021082F01AtanMagnitude q11EdgeS005G021082F01AtanPositive q11EdgeS005G021082F01AtanValue
    q11EdgeS005G021082F01AtanMagnitude_exact q11EdgeS005G021082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082F01AtanArgument = N3.frac (47863842577595348406661) (23459739352850000000000) := by simp only [q11EdgeS005G021082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 23459739352850000000000 ≤ (47863842577595348406661 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G021082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082F01AtanPositive.lo = N3.frac (3288344366048958140552913153220849475762607691628934218895319327663409547205552063896490075304031622859261463017922000129864392045605559620204392901171624049456145715370513401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc75b748e1bdb29f
  have hBridge10 : q11EdgeS005G021082F01AtanPositive.hi = N3.frac (16441721830258201191310618537997059429821662945309091647140373446518796144155289655404419075085424685763523483076681513072039447413766005644421137737562622093388420466912975907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81c0685ca0c2512c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1226034523816 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3288344366048958140552913153220849475762607691628934218895319327663409547205552063896490075304031622859261463017922000129864392045605559620204392901171624049456145715370513401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2692852601072337406614092487019602936975874816991529976140507738822080665401053647232060637362806258832300982884589236583827085879853449373787049351580168634081172486331826176 rfl
  have hInt13 : (3288344366048958140552913153220849475762607691628934218895319327663409547205552063896490075304031622859261463017922000129864392045605559620204392901171624049456145715370513401 : Int) * 1099511627776 < ((1226034523816 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 256144997581296804080790110852381139256098002288667092704989454695726271779917659262277388813600796344932830845929631388376740542334701227956621153688669765918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS005G021082F01AtanPositive.lo) = N3.frac (1226034523816) 1099511627776 := root129_rdn_cert (1226034523816 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1226034523818 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (16441721830258201191310618537997059429821662945309091647140373446518796144155289655404419075085424685763523483076681513072039447413766005644421137737562622093388420466912975907 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13464263102635402743058648244259946800604770399735435754337192356037936977856525181705136825209481501005395792990661580029554125527673617984240130072622011005000089241839992831 rfl
  have hInt17 : (16441721830258201191310618537997059429821662945309091647140373446518796144155289655404419075085424685763523483076681513072039447413766005644421137737562622093388420466912975907 : Int) * 1099511627776 ≤ (1226034523818 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1280724890632768310415764745099973580555093696665549589890293611551097708048331350766553305672553774880773275661932759831465006583267135024478222453722180994999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS005G021082F01AtanPositive.hi) = N3.frac (1226034523818) 1099511627776 := root129_rup_cert (1226034523818 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G021082F01AtanValue.lo = N3.frac (153254315477) (137438953472) := by simp only [q11EdgeS005G021082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G021082F01AtanValue.hi = N3.frac (613017261909) (549755813888) := by simp only [q11EdgeS005G021082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1226034523816 : Int) * 137438953472 = (153254315477 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G021082F01AtanPositive.lo) = q11EdgeS005G021082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1226034523818 : Int) * 549755813888 = (613017261909 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G021082F01AtanPositive.hi) = q11EdgeS005G021082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G021082F01 : EV := ⟨⟨((268145903201 : Rat) / 549755813888), ((536291806407 : Rat) / 1099511627776)⟩, ⟨((98723902471 : Rat) / 137438953472), ((789791219769 : Rat) / 1099511627776)⟩, ⟨((153254315477 : Rat) / 137438953472), ((613017261909 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G021082F01AtU_exact : edge q11EdgeS005G021082F01U q11EdgeS005G021082Y = q11EdgeS005G021082F01 := by
  refine q11Edge082_exact q11EdgeS005G021082F01U q11EdgeS005G021082Y q11EdgeS005G021082F01LogArgument q11EdgeS005G021082F01AtanArgument q11EdgeS005G021082F01LogValue q11EdgeS005G021082F01AtanValue q11EdgeS005G021082F01
    q11EdgeS005G021082F01LogArgument_exact q11EdgeS005G021082F01AtanArgument_exact q11EdgeS005G021082F01LogValue_exact q11EdgeS005G021082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082F01U = N3.frac (47863842577595348406661) (25989659636683470445000) := by simp only [q11EdgeS005G021082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 25989659636683470445000 ≤ (47863842577595348406661 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G021082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (5197931927336694089 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 5197931927336694089 ≤ (4691947870570000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G021082F01LogValue.lo = N3.frac (98723902471) (68719476736) := by simp only [q11EdgeS005G021082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G021082F01LogValue.hi = N3.frac (789791219769) (549755813888) := by simp only [q11EdgeS005G021082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (98723902471 : Int) * (137438953472 : Int) = (98723902471 : Int) * 2 * 68719476736 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F01LogValue.lo) = N3.frac (98723902471) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (789791219769 : Int) * (1099511627776 : Int) = (789791219769 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F01LogValue.hi) = N3.frac (789791219769) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G021082F01AtanValue.lo = N3.frac (153254315477) (137438953472) := by simp only [q11EdgeS005G021082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G021082F01AtanValue.hi = N3.frac (613017261909) (549755813888) := by simp only [q11EdgeS005G021082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((98723902471 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-38715051001 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F01LogValue.lo) - (1 : Rat)) = N3.frac (-38715051001) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (3571991621559255918881842135040000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (47863842577595348406661 : Int) * (-38715051001 : Int) * (3571991621559255918881842135040000 : Int) = (-1853051106495439213504244703117661 : Int) * 25989659636683470445000 * 137438953472 := by decide +kernel
  have hBridge47 : (q11EdgeS005G021082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F01LogValue.lo) - (1 : Rat))) = N3.frac (-1853051106495439213504244703117661) (3571991621559255918881842135040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (5581236908686337373252878336 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (4691947870570000000 : Int) * (153254315477 : Int) * (5581236908686337373252878336 : Int) = (5617666087171665186030390625 : Int) * 5197931927336694089 * 137438953472 := by decide +kernel
  have hBridge52 : (q11EdgeS005G021082Y * q11EdgeS005G021082F01AtanValue.lo) = N3.frac (5617666087171665186030390625) (5581236908686337373252878336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3571991621559255918881842135040000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (5581236908686337373252878336 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (3571991621559255918881842135040000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-1853051106495439213504244703117661 : Int) * 5581236908686337373252878336 + (5617666087171665186030390625 : Int) * 3571991621559255918881842135040000) * (3571991621559255918881842135040000 : Int) = (1742255189294426505555205296882339 : Int) * 3571991621559255918881842135040000 * 5581236908686337373252878336 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G021082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082F01AtanValue.lo)) = N3.frac (1742255189294426505555205296882339) (3571991621559255918881842135040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((789791219769 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-309720408007 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F01LogValue.hi) - (1 : Rat)) = N3.frac (-309720408007) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (28575932972474047351054737080320000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (47863842577595348406661 : Int) * (-309720408007 : Int) * (28575932972474047351054737080320000 : Int) = (-14824408851915649865456362276534627 : Int) * 25989659636683470445000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G021082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F01LogValue.hi) - (1 : Rat))) = N3.frac (-14824408851915649865456362276534627) (28575932972474047351054737080320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (22324947634745349493011513344 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (4691947870570000000 : Int) * (613017261909 : Int) * (22324947634745349493011513344 : Int) = (22470664348723316586860390625 : Int) * 5197931927336694089 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G021082Y * q11EdgeS005G021082F01AtanValue.hi) = N3.frac (22470664348723316586860390625) (22324947634745349493011513344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (28575932972474047351054737080320000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (22324947634745349493011513344 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (28575932972474047351054737080320000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-14824408851915649865456362276534627 : Int) * 22324947634745349493011513344 + (22470664348723316586860390625 : Int) * 28575932972474047351054737080320000) * (28575932972474047351054737080320000 : Int) = (13938041514450195365724937723465373 : Int) * 28575932972474047351054737080320000 * 22324947634745349493011513344 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G021082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082F01AtanValue.hi)) = N3.frac (13938041514450195365724937723465373) (28575932972474047351054737080320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3571991621559255918881842135040000 : Nat) := by decide +kernel
  have hInt79 : (536291806402 : Int) * 3571991621559255918881842135040000 ≤ (1742255189294426505555205296882339 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1742255189294426505555205296882339 : Int) * 1099511627776 < ((536291806402 : Int)+1) * 3571991621559255918881842135040000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G021082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082F01AtanValue.lo))) = N3.frac (536291806402) 1099511627776 := root129_rdn_cert (536291806402 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (28575932972474047351054737080320000 : Nat) := by decide +kernel
  have hInt83 : ((536291806407 : Int)-1) * 28575932972474047351054737080320000 < (13938041514450195365724937723465373 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (13938041514450195365724937723465373 : Int) * 1099511627776 ≤ (536291806407 : Int) * 28575932972474047351054737080320000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G021082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082F01AtanValue.hi))) = N3.frac (536291806407) 1099511627776 := root129_rup_cert (536291806407 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G021082F01.g.lo = N3.frac (268145903201) (549755813888) := by simp only [q11EdgeS005G021082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (536291806402 : Int) * 549755813888 = (268145903201 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G021082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082F01AtanValue.lo))) = q11EdgeS005G021082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G021082F01.g.hi = N3.frac (536291806407) (1099511627776) := by simp only [q11EdgeS005G021082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (536291806407 : Int) * 1099511627776 = (536291806407 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G021082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082F01AtanValue.hi))) = q11EdgeS005G021082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G021082F01.l.lo = N3.frac (98723902471) (137438953472) := by simp only [q11EdgeS005G021082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (98723902471 : Int) * 137438953472 = (98723902471 : Int) * 137438953472 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F01LogValue.lo) = q11EdgeS005G021082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G021082F01.l.hi = N3.frac (789791219769) (1099511627776) := by simp only [q11EdgeS005G021082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (789791219769 : Int) * 1099511627776 = (789791219769 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F01LogValue.hi) = q11EdgeS005G021082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G021082F01.a.lo = N3.frac (153254315477) (137438953472) := by simp only [q11EdgeS005G021082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (153254315477 : Int) * 137438953472 = (153254315477 : Int) * 137438953472 := by decide +kernel
  have hBridge110 : q11EdgeS005G021082F01AtanValue.lo = q11EdgeS005G021082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G021082F01.a.hi = N3.frac (613017261909) (549755813888) := by simp only [q11EdgeS005G021082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (613017261909 : Int) * 549755813888 = (613017261909 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G021082F01AtanValue.hi = q11EdgeS005G021082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G021082F01_exact : edge (q11EdgeS005G021082X + frequencyEdge 1) q11EdgeS005G021082Y = q11EdgeS005G021082F01 := by
  rw [q11EdgeS005G021082F01U_exact]
  exact q11EdgeS005G021082F01AtU_exact

end Li2Lean.P0.Q11Data
end
