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

def q11EdgeS005G021082F03U : Rat := ((99843161850962289296661 : Rat) / 25989659636683470445000)
def q11EdgeS005G021082F03LogArgument : Rat := ((10519016338901110371290142275856168322065748921 : Rat) / 675462408030653980970098047889188498025000000)
def q11EdgeS005G021082F03AtanArgument : Rat := ((99843161850962289296661 : Rat) / 23459739352850000000000)
theorem q11EdgeS005G021082F03U_exact : q11EdgeS005G021082X + frequencyEdge 3 = q11EdgeS005G021082F03U := by
  have hBridge1 : q11EdgeS005G021082X = N3.frac (8879353122570142739161) (25989659636683470445000) := by simp only [q11EdgeS005G021082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((8879353122570142739161 : Int) * 2 + (7 : Int) * 25989659636683470445000) * (25989659636683470445000 : Int) = (99843161850962289296661 : Int) * 25989659636683470445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G021082X + frequencyEdge 3) = N3.frac (99843161850962289296661) (25989659636683470445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G021082F03U = N3.frac (99843161850962289296661) (25989659636683470445000) := by simp only [q11EdgeS005G021082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (99843161850962289296661 : Int) * 25989659636683470445000 = (99843161850962289296661 : Int) * 25989659636683470445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G021082X + frequencyEdge 3) = q11EdgeS005G021082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G021082F03LogArgument_exact : q11EdgeS005G021082F03U ^ 2 + q11EdgeS005G021082Y ^ 2 = q11EdgeS005G021082F03LogArgument := by
  have hBridge1 : q11EdgeS005G021082F03U = N3.frac (99843161850962289296661) (25989659636683470445000) := by simp only [q11EdgeS005G021082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (99843161850962289296661 : Int) * (99843161850962289296661 : Int) * (675462408030653980970098047889188498025000000 : Int) = (9968656968397451434487019775856168322065748921 : Int) * 25989659636683470445000 * 25989659636683470445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082F03U * q11EdgeS005G021082F03U) = N3.frac (9968656968397451434487019775856168322065748921) (675462408030653980970098047889188498025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F03U ^ 2) = (q11EdgeS005G021082F03U * q11EdgeS005G021082F03U) := pow_two q11EdgeS005G021082F03U
  have hBridge8 : (q11EdgeS005G021082F03U ^ 2) = N3.frac (9968656968397451434487019775856168322065748921) (675462408030653980970098047889188498025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((9968656968397451434487019775856168322065748921 : Int) * 27018496321226159238803921915567539921 + (22014374820146357472124900000000000000 : Int) * 675462408030653980970098047889188498025000000) * (675462408030653980970098047889188498025000000 : Int) = (10519016338901110371290142275856168322065748921 : Int) * 675462408030653980970098047889188498025000000 * 27018496321226159238803921915567539921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G021082F03U ^ 2) + (q11EdgeS005G021082Y ^ 2)) = N3.frac (10519016338901110371290142275856168322065748921) (675462408030653980970098047889188498025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G021082F03LogArgument = N3.frac (10519016338901110371290142275856168322065748921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10519016338901110371290142275856168322065748921 : Int) * 675462408030653980970098047889188498025000000 = (10519016338901110371290142275856168322065748921 : Int) * 675462408030653980970098047889188498025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G021082F03U ^ 2) + (q11EdgeS005G021082Y ^ 2)) = q11EdgeS005G021082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G021082F03AtanArgument_exact : q11EdgeS005G021082F03U / q11EdgeS005G021082Y = q11EdgeS005G021082F03AtanArgument := by
  have hBridge1 : q11EdgeS005G021082F03U = N3.frac (99843161850962289296661) (25989659636683470445000) := by simp only [q11EdgeS005G021082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082Y = N3.frac (4691947870570000000) (5197931927336694089) := by simp only [q11EdgeS005G021082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4691947870570000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (99843161850962289296661 : Int) * 5197931927336694089 * (23459739352850000000000 : Int) = (99843161850962289296661 : Int) * 25989659636683470445000 * (4691947870570000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082F03U / q11EdgeS005G021082Y) = N3.frac (99843161850962289296661) (23459739352850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G021082F03AtanArgument = N3.frac (99843161850962289296661) (23459739352850000000000) := by simp only [q11EdgeS005G021082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (99843161850962289296661 : Int) * 23459739352850000000000 = (99843161850962289296661 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G021082F03U / q11EdgeS005G021082Y) = q11EdgeS005G021082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G021082F03LogK : Int := 4
def q11EdgeS005G021082F03LogDown : Rat := ((133771563375 : Rat) / 137438953472)
def q11EdgeS005G021082F03LogUp : Rat := ((1070172507001 : Rat) / 1099511627776)
def q11EdgeS005G021082F03LogY : Rat := ((-3667390097 : Rat) / 271210516847)
theorem q11EdgeS005G021082F03LogK_exact : logRed q11EdgeS005G021082F03LogArgument = q11EdgeS005G021082F03LogK := by
  have hBridge1 : q11EdgeS005G021082F03LogArgument = N3.frac (10519016338901110371290142275856168322065748921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (675462408030653980970098047889188498025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (241183012454256372691235482189569415704889481 : Int) * 10519016338901110371290142275856168322065748921 + (-3755957427843383000469870058081929411202548952 : Int) * 675462408030653980970098047889188498025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G021082F03LogArgument.num = (10519016338901110371290142275856168322065748921 : Int) ∧ q11EdgeS005G021082F03LogArgument.den = (675462408030653980970098047889188498025000000 : Nat) := N3.canonical hInt2 (241183012454256372691235482189569415704889481) (-3755957427843383000469870058081929411202548952) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 152 ≤ 10519016338901110371290142275856168322065748921 := by decide +kernel
  have hInt6 : (10519016338901110371290142275856168322065748921 : Nat) < 2 ^ (152 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 10519016338901110371290142275856168322065748921 = 152 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 148 ≤ 675462408030653980970098047889188498025000000 := by decide +kernel
  have hInt9 : (675462408030653980970098047889188498025000000 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 675462408030653980970098047889188498025000000 = 148 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (10807398528490463695521568766227015968400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10519016338901110371290142275856168322065748921 : Int) * 1 * (10807398528490463695521568766227015968400000000 : Int) = (10519016338901110371290142275856168322065748921 : Int) * 675462408030653980970098047889188498025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082F03LogArgument / pow2z (4 : Int)) = N3.frac (10519016338901110371290142275856168322065748921) (10807398528490463695521568766227015968400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (10807398528490463695521568766227015968400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (10519016338901110371290142275856168322065748921 : Int) * 3 ≤ (4 : Int) * 10807398528490463695521568766227015968400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G021082F03LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (10807398528490463695521568766227015968400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 10807398528490463695521568766227015968400000000 ≤ (10519016338901110371290142275856168322065748921 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G021082F03LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (152 : Int) - 148 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G021082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G021082F03LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 10519016338901110371290142275856168322065748921 : Int) - (Nat.log2 675462408030653980970098047889188498025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G021082F03LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G021082F03LogDown_exact : rdn (q11EdgeS005G021082F03LogArgument / pow2z q11EdgeS005G021082F03LogK) = q11EdgeS005G021082F03LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G021082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G021082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G021082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F03LogArgument = N3.frac (10519016338901110371290142275856168322065748921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (10807398528490463695521568766227015968400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10519016338901110371290142275856168322065748921 : Int) * 1 * (10807398528490463695521568766227015968400000000 : Int) = (10519016338901110371290142275856168322065748921 : Int) * 675462408030653980970098047889188498025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082F03LogArgument / pow2z q11EdgeS005G021082F03LogK) = N3.frac (10519016338901110371290142275856168322065748921) (10807398528490463695521568766227015968400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10807398528490463695521568766227015968400000000 : Nat) := by decide +kernel
  have hInt17 : (1070172507000 : Int) * 10807398528490463695521568766227015968400000000 ≤ (10519016338901110371290142275856168322065748921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (10519016338901110371290142275856168322065748921 : Int) * 1099511627776 < ((1070172507000 : Int)+1) * 10807398528490463695521568766227015968400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G021082F03LogArgument / pow2z q11EdgeS005G021082F03LogK)) = N3.frac (1070172507000) 1099511627776 := root129_rdn_cert (1070172507000 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G021082F03LogDown = N3.frac (133771563375) (137438953472) := by simp only [q11EdgeS005G021082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1070172507000 : Int) * 137438953472 = (133771563375 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G021082F03LogArgument / pow2z q11EdgeS005G021082F03LogK)) = q11EdgeS005G021082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G021082F03LogUp_exact : rup (q11EdgeS005G021082F03LogArgument / pow2z q11EdgeS005G021082F03LogK) = q11EdgeS005G021082F03LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G021082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G021082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G021082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F03LogArgument = N3.frac (10519016338901110371290142275856168322065748921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (10807398528490463695521568766227015968400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10519016338901110371290142275856168322065748921 : Int) * 1 * (10807398528490463695521568766227015968400000000 : Int) = (10519016338901110371290142275856168322065748921 : Int) * 675462408030653980970098047889188498025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082F03LogArgument / pow2z q11EdgeS005G021082F03LogK) = N3.frac (10519016338901110371290142275856168322065748921) (10807398528490463695521568766227015968400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10807398528490463695521568766227015968400000000 : Nat) := by decide +kernel
  have hInt17 : ((1070172507001 : Int)-1) * 10807398528490463695521568766227015968400000000 < (10519016338901110371290142275856168322065748921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (10519016338901110371290142275856168322065748921 : Int) * 1099511627776 ≤ (1070172507001 : Int) * 10807398528490463695521568766227015968400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G021082F03LogArgument / pow2z q11EdgeS005G021082F03LogK)) = N3.frac (1070172507001) 1099511627776 := root129_rup_cert (1070172507001 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G021082F03LogUp = N3.frac (1070172507001) (1099511627776) := by simp only [q11EdgeS005G021082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1070172507001 : Int) * 1099511627776 = (1070172507001 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G021082F03LogArgument / pow2z q11EdgeS005G021082F03LogK)) = q11EdgeS005G021082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G021082F03LogY_exact : logCoordinate q11EdgeS005G021082F03LogDown = q11EdgeS005G021082F03LogY := by
  have hBridge1 : q11EdgeS005G021082F03LogDown = N3.frac (133771563375) (137438953472) := by simp only [q11EdgeS005G021082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((133771563375 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-3667390097 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G021082F03LogDown - (1 : Rat)) = N3.frac (-3667390097) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((133771563375 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (271210516847 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G021082F03LogDown + (1 : Rat)) = N3.frac (271210516847) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (271210516847 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (271210516847 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-3667390097 : Int) * 137438953472 * (271210516847 : Int) = (-3667390097 : Int) * 137438953472 * (271210516847 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G021082F03LogDown - (1 : Rat)) / (q11EdgeS005G021082F03LogDown + (1 : Rat))) = N3.frac (-3667390097) (271210516847) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G021082F03LogDown = ((q11EdgeS005G021082F03LogDown - (1 : Rat)) / (q11EdgeS005G021082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G021082F03LogDown = N3.frac (-3667390097) (271210516847) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G021082F03LogY = N3.frac (-3667390097) (271210516847) := by simp only [q11EdgeS005G021082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (271210516847 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (271210516847 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-3667390097 : Int) * 271210516847 = (-3667390097 : Int) * 271210516847 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G021082F03LogDown = q11EdgeS005G021082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G021082F03LogH0 : Rat := ((1065852075232851212664073268020017620428054213841846294996510128462715534938714196143261756571630139098999773144293556 : Rat) / 1065787107453637090096247885012710797819361282362178809343154477641766481554756450633704842340840735487780701920594255)
def q11EdgeS005G021082F03LogH1 : Rat := ((4830407897337224796684695172162370919771766460936011671591680287054971827014792006957719509189 : Rat) / 14489633803942261881566699646429232145363445109442360600359393055030204200779837199691345635695)
def q11EdgeS005G021082F03LogH2 : Rat := ((39403162507479776087055943743069067288009479664852147843148604531999136 : Rat) / 196990080198994465103286313616808527945380380700475322244721435267859855)
def q11EdgeS005G021082F03LogH3 : Rat := ((535701755574465050500831655435388586288223018159 : Rat) / 3749378977455437549690057462987950906560312479733)
def q11EdgeS005G021082F03LogH4 : Rat := ((809227636683697742060180 : Rat) / 7281959300393270211319491)
def q11EdgeS005G021082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G021082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G021082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G021082F03LogP1 : Rat := ((13449750123573669409 : Rat) / 73555144448416870821409)
def q11EdgeS005G021082F03LogP2 : Rat := ((180895778386569935537847271204822409281 : Rat) / 5410359274827471211673964593056206214372745281)
def q11EdgeS005G021082F03LogP3 : Rat := ((2433003017708724106325881955499439498624619281045187384929 : Rat) / 397959757977766596168255179023855612010869455960556206554992798520929)
def q11EdgeS005G021082F03LogP4 : Rat := ((32723282638083022630493776201282088785872659263072922254814063645673474936961 : Rat) / 29271987482711640164781211406927741707804939615035071919917965767737786264201691312507768961)
def q11EdgeS005G021082F03LogP5 : Rat := ((440119974705293244320224498499297236377055480501929221443360308694348779247730514770265729126049 : Rat) / 2153105267583105232517672494975173328928002590630664261299301975033871679908598890169100691597658051490466064486049)
def q11EdgeS005G021082F03LogP6 : Rat := ((5919503684179758067325289024719412115177275255766405366504882309220378098354807964333151836055286331854721616335041 : Rat) / 158371968969722563983699440899105956453225394476649086539439257913139261332304116901481688858109536656108598764578950080840490810051023041)
theorem q11EdgeS005G021082F03LogH6_exact : hsum (q11EdgeS005G021082F03LogY ^ 2) 6 0 = q11EdgeS005G021082F03LogH6 := by
  have hBridge1 : q11EdgeS005G021082F03LogY = N3.frac (-3667390097) (271210516847) := by simp only [q11EdgeS005G021082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (271210516847 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (271210516847 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (73555144448416870821409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3667390097 : Int) * (-3667390097 : Int) * (73555144448416870821409 : Int) = (13449750123573669409 : Int) * 271210516847 * 271210516847 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082F03LogY * q11EdgeS005G021082F03LogY) = N3.frac (13449750123573669409) (73555144448416870821409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F03LogY ^ 2) = (q11EdgeS005G021082F03LogY * q11EdgeS005G021082F03LogY) := pow_two q11EdgeS005G021082F03LogY
  have hBridge8 : (q11EdgeS005G021082F03LogY ^ 2) = N3.frac (13449750123573669409) (73555144448416870821409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G021082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G021082F03LogH5_exact : hsum (q11EdgeS005G021082F03LogY ^ 2) 5 1 = q11EdgeS005G021082F03LogH5 := by
  have hBridge1 : q11EdgeS005G021082F03LogY = N3.frac (-3667390097) (271210516847) := by simp only [q11EdgeS005G021082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (271210516847 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (271210516847 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (73555144448416870821409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3667390097 : Int) * (-3667390097 : Int) * (73555144448416870821409 : Int) = (13449750123573669409 : Int) * 271210516847 * 271210516847 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082F03LogY * q11EdgeS005G021082F03LogY) = N3.frac (13449750123573669409) (73555144448416870821409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F03LogY ^ 2) = (q11EdgeS005G021082F03LogY * q11EdgeS005G021082F03LogY) := pow_two q11EdgeS005G021082F03LogY
  have hBridge8 : (q11EdgeS005G021082F03LogY ^ 2) = N3.frac (13449750123573669409) (73555144448416870821409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (73555144448416870821409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13449750123573669409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 73555144448416870821409 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082F03LogY ^ 2) * q11EdgeS005G021082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G021082F03LogY ^ 2) * q11EdgeS005G021082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G021082F03LogY ^ 2) * q11EdgeS005G021082F03LogH6)) = q11EdgeS005G021082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082F03LogY ^ 2) 5 0 q11EdgeS005G021082F03LogH6 q11EdgeS005G021082F03LogH5 q11EdgeS005G021082F03LogH6_exact hBridge32
theorem q11EdgeS005G021082F03LogH4_exact : hsum (q11EdgeS005G021082F03LogY ^ 2) 4 2 = q11EdgeS005G021082F03LogH4 := by
  have hBridge1 : q11EdgeS005G021082F03LogY = N3.frac (-3667390097) (271210516847) := by simp only [q11EdgeS005G021082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (271210516847 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (271210516847 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (73555144448416870821409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3667390097 : Int) * (-3667390097 : Int) * (73555144448416870821409 : Int) = (13449750123573669409 : Int) * 271210516847 * 271210516847 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082F03LogY * q11EdgeS005G021082F03LogY) = N3.frac (13449750123573669409) (73555144448416870821409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F03LogY ^ 2) = (q11EdgeS005G021082F03LogY * q11EdgeS005G021082F03LogY) := pow_two q11EdgeS005G021082F03LogY
  have hBridge8 : (q11EdgeS005G021082F03LogY ^ 2) = N3.frac (13449750123573669409) (73555144448416870821409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F03LogH4 = N3.frac (809227636683697742060180) (7281959300393270211319491) := by simp only [q11EdgeS005G021082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (73555144448416870821409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (809106588932585579035499 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13449750123573669409 : Int) * (1 : Int) * (809106588932585579035499 : Int) = (13449750123573669409 : Int) * 73555144448416870821409 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082F03LogY ^ 2) * q11EdgeS005G021082F03LogH5) = N3.frac (13449750123573669409) (809106588932585579035499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (809106588932585579035499 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7281959300393270211319491 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 809106588932585579035499 + (13449750123573669409 : Int) * 9) * (7281959300393270211319491 : Int) = (809227636683697742060180 : Int) * 9 * 809106588932585579035499 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G021082F03LogY ^ 2) * q11EdgeS005G021082F03LogH5)) = N3.frac (809227636683697742060180) (7281959300393270211319491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7281959300393270211319491 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7281959300393270211319491 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (809227636683697742060180 : Int) * 7281959300393270211319491 = (809227636683697742060180 : Int) * 7281959300393270211319491 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G021082F03LogY ^ 2) * q11EdgeS005G021082F03LogH5)) = q11EdgeS005G021082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082F03LogY ^ 2) 4 1 q11EdgeS005G021082F03LogH5 q11EdgeS005G021082F03LogH4 q11EdgeS005G021082F03LogH5_exact hBridge32
theorem q11EdgeS005G021082F03LogH3_exact : hsum (q11EdgeS005G021082F03LogY ^ 2) 3 3 = q11EdgeS005G021082F03LogH3 := by
  have hBridge1 : q11EdgeS005G021082F03LogY = N3.frac (-3667390097) (271210516847) := by simp only [q11EdgeS005G021082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (271210516847 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (271210516847 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (73555144448416870821409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3667390097 : Int) * (-3667390097 : Int) * (73555144448416870821409 : Int) = (13449750123573669409 : Int) * 271210516847 * 271210516847 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082F03LogY * q11EdgeS005G021082F03LogY) = N3.frac (13449750123573669409) (73555144448416870821409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F03LogY ^ 2) = (q11EdgeS005G021082F03LogY * q11EdgeS005G021082F03LogY) := pow_two q11EdgeS005G021082F03LogY
  have hBridge8 : (q11EdgeS005G021082F03LogY ^ 2) = N3.frac (13449750123573669409) (73555144448416870821409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F03LogH3 = N3.frac (535701755574465050500831655435388586288223018159) (3749378977455437549690057462987950906560312479733) := by simp only [q11EdgeS005G021082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082F03LogH4 = N3.frac (809227636683697742060180) (7281959300393270211319491) := by simp only [q11EdgeS005G021082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (73555144448416870821409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7281959300393270211319491 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (535625568207919649955722494712564415222901782819 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13449750123573669409 : Int) * (809227636683697742060180 : Int) * (535625568207919649955722494712564415222901782819 : Int) = (10883909506485792158451531832024437903033620 : Int) * 73555144448416870821409 * 7281959300393270211319491 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082F03LogY ^ 2) * q11EdgeS005G021082F03LogH4) = N3.frac (10883909506485792158451531832024437903033620) (535625568207919649955722494712564415222901782819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (535625568207919649955722494712564415222901782819 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3749378977455437549690057462987950906560312479733 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 535625568207919649955722494712564415222901782819 + (10883909506485792158451531832024437903033620 : Int) * 7) * (3749378977455437549690057462987950906560312479733 : Int) = (535701755574465050500831655435388586288223018159 : Int) * 7 * 535625568207919649955722494712564415222901782819 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G021082F03LogY ^ 2) * q11EdgeS005G021082F03LogH4)) = N3.frac (535701755574465050500831655435388586288223018159) (3749378977455437549690057462987950906560312479733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3749378977455437549690057462987950906560312479733 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3749378977455437549690057462987950906560312479733 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (535701755574465050500831655435388586288223018159 : Int) * 3749378977455437549690057462987950906560312479733 = (535701755574465050500831655435388586288223018159 : Int) * 3749378977455437549690057462987950906560312479733 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G021082F03LogY ^ 2) * q11EdgeS005G021082F03LogH4)) = q11EdgeS005G021082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082F03LogY ^ 2) 3 2 q11EdgeS005G021082F03LogH4 q11EdgeS005G021082F03LogH3 q11EdgeS005G021082F03LogH4_exact hBridge32
theorem q11EdgeS005G021082F03LogH2_exact : hsum (q11EdgeS005G021082F03LogY ^ 2) 2 4 = q11EdgeS005G021082F03LogH2 := by
  have hBridge1 : q11EdgeS005G021082F03LogY = N3.frac (-3667390097) (271210516847) := by simp only [q11EdgeS005G021082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (271210516847 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (271210516847 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (73555144448416870821409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3667390097 : Int) * (-3667390097 : Int) * (73555144448416870821409 : Int) = (13449750123573669409 : Int) * 271210516847 * 271210516847 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082F03LogY * q11EdgeS005G021082F03LogY) = N3.frac (13449750123573669409) (73555144448416870821409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F03LogY ^ 2) = (q11EdgeS005G021082F03LogY * q11EdgeS005G021082F03LogY) := pow_two q11EdgeS005G021082F03LogY
  have hBridge8 : (q11EdgeS005G021082F03LogY ^ 2) = N3.frac (13449750123573669409) (73555144448416870821409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F03LogH2 = N3.frac (39403162507479776087055943743069067288009479664852147843148604531999136) (196990080198994465103286313616808527945380380700475322244721435267859855) := by simp only [q11EdgeS005G021082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082F03LogH3 = N3.frac (535701755574465050500831655435388586288223018159) (3749378977455437549690057462987950906560312479733) := by simp only [q11EdgeS005G021082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (73555144448416870821409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3749378977455437549690057462987950906560312479733 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (39398016039798893020657262723361705589076076140095064448944287053571971 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13449750123573669409 : Int) * (535701755574465050500831655435388586288223018159 : Int) * (39398016039798893020657262723361705589076076140095064448944287053571971 : Int) = (1029293536176613279736203941472339786680704951416678840863495685433 : Int) * 73555144448416870821409 * 3749378977455437549690057462987950906560312479733 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082F03LogY ^ 2) * q11EdgeS005G021082F03LogH3) = N3.frac (1029293536176613279736203941472339786680704951416678840863495685433) (39398016039798893020657262723361705589076076140095064448944287053571971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (39398016039798893020657262723361705589076076140095064448944287053571971 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (196990080198994465103286313616808527945380380700475322244721435267859855 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 39398016039798893020657262723361705589076076140095064448944287053571971 + (1029293536176613279736203941472339786680704951416678840863495685433 : Int) * 5) * (196990080198994465103286313616808527945380380700475322244721435267859855 : Int) = (39403162507479776087055943743069067288009479664852147843148604531999136 : Int) * 5 * 39398016039798893020657262723361705589076076140095064448944287053571971 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G021082F03LogY ^ 2) * q11EdgeS005G021082F03LogH3)) = N3.frac (39403162507479776087055943743069067288009479664852147843148604531999136) (196990080198994465103286313616808527945380380700475322244721435267859855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (196990080198994465103286313616808527945380380700475322244721435267859855 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (196990080198994465103286313616808527945380380700475322244721435267859855 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (39403162507479776087055943743069067288009479664852147843148604531999136 : Int) * 196990080198994465103286313616808527945380380700475322244721435267859855 = (39403162507479776087055943743069067288009479664852147843148604531999136 : Int) * 196990080198994465103286313616808527945380380700475322244721435267859855 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G021082F03LogY ^ 2) * q11EdgeS005G021082F03LogH3)) = q11EdgeS005G021082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082F03LogY ^ 2) 2 3 q11EdgeS005G021082F03LogH3 q11EdgeS005G021082F03LogH2 q11EdgeS005G021082F03LogH3_exact hBridge32
theorem q11EdgeS005G021082F03LogH1_exact : hsum (q11EdgeS005G021082F03LogY ^ 2) 1 5 = q11EdgeS005G021082F03LogH1 := by
  have hBridge1 : q11EdgeS005G021082F03LogY = N3.frac (-3667390097) (271210516847) := by simp only [q11EdgeS005G021082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (271210516847 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (271210516847 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (73555144448416870821409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3667390097 : Int) * (-3667390097 : Int) * (73555144448416870821409 : Int) = (13449750123573669409 : Int) * 271210516847 * 271210516847 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082F03LogY * q11EdgeS005G021082F03LogY) = N3.frac (13449750123573669409) (73555144448416870821409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F03LogY ^ 2) = (q11EdgeS005G021082F03LogY * q11EdgeS005G021082F03LogY) := pow_two q11EdgeS005G021082F03LogY
  have hBridge8 : (q11EdgeS005G021082F03LogY ^ 2) = N3.frac (13449750123573669409) (73555144448416870821409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F03LogH1 = N3.frac (4830407897337224796684695172162370919771766460936011671591680287054971827014792006957719509189) (14489633803942261881566699646429232145363445109442360600359393055030204200779837199691345635695) := by simp only [q11EdgeS005G021082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082F03LogH2 = N3.frac (39403162507479776087055943743069067288009479664852147843148604531999136) (196990080198994465103286313616808527945380380700475322244721435267859855) := by simp only [q11EdgeS005G021082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (73555144448416870821409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (196990080198994465103286313616808527945380380700475322244721435267859855 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14489633803942261881566699646429232145363445109442360600359393055030204200779837199691345635695 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13449750123573669409 : Int) * (39403162507479776087055943743069067288009479664852147843148604531999136 : Int) * (14489633803942261881566699646429232145363445109442360600359393055030204200779837199691345635695 : Int) = (529962689804169495795290019293537983951424455224804805215935378237093421512940393937630624 : Int) * 73555144448416870821409 * 196990080198994465103286313616808527945380380700475322244721435267859855 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082F03LogY ^ 2) * q11EdgeS005G021082F03LogH2) = N3.frac (529962689804169495795290019293537983951424455224804805215935378237093421512940393937630624) (14489633803942261881566699646429232145363445109442360600359393055030204200779837199691345635695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14489633803942261881566699646429232145363445109442360600359393055030204200779837199691345635695 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14489633803942261881566699646429232145363445109442360600359393055030204200779837199691345635695 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14489633803942261881566699646429232145363445109442360600359393055030204200779837199691345635695 + (529962689804169495795290019293537983951424455224804805215935378237093421512940393937630624 : Int) * 3) * (14489633803942261881566699646429232145363445109442360600359393055030204200779837199691345635695 : Int) = (4830407897337224796684695172162370919771766460936011671591680287054971827014792006957719509189 : Int) * 3 * 14489633803942261881566699646429232145363445109442360600359393055030204200779837199691345635695 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G021082F03LogY ^ 2) * q11EdgeS005G021082F03LogH2)) = N3.frac (4830407897337224796684695172162370919771766460936011671591680287054971827014792006957719509189) (14489633803942261881566699646429232145363445109442360600359393055030204200779837199691345635695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14489633803942261881566699646429232145363445109442360600359393055030204200779837199691345635695 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14489633803942261881566699646429232145363445109442360600359393055030204200779837199691345635695 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4830407897337224796684695172162370919771766460936011671591680287054971827014792006957719509189 : Int) * 14489633803942261881566699646429232145363445109442360600359393055030204200779837199691345635695 = (4830407897337224796684695172162370919771766460936011671591680287054971827014792006957719509189 : Int) * 14489633803942261881566699646429232145363445109442360600359393055030204200779837199691345635695 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G021082F03LogY ^ 2) * q11EdgeS005G021082F03LogH2)) = q11EdgeS005G021082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082F03LogY ^ 2) 1 4 q11EdgeS005G021082F03LogH2 q11EdgeS005G021082F03LogH1 q11EdgeS005G021082F03LogH2_exact hBridge32
theorem q11EdgeS005G021082F03LogH0_exact : hsum (q11EdgeS005G021082F03LogY ^ 2) 0 6 = q11EdgeS005G021082F03LogH0 := by
  have hBridge1 : q11EdgeS005G021082F03LogY = N3.frac (-3667390097) (271210516847) := by simp only [q11EdgeS005G021082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (271210516847 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (271210516847 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (73555144448416870821409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3667390097 : Int) * (-3667390097 : Int) * (73555144448416870821409 : Int) = (13449750123573669409 : Int) * 271210516847 * 271210516847 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082F03LogY * q11EdgeS005G021082F03LogY) = N3.frac (13449750123573669409) (73555144448416870821409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F03LogY ^ 2) = (q11EdgeS005G021082F03LogY * q11EdgeS005G021082F03LogY) := pow_two q11EdgeS005G021082F03LogY
  have hBridge8 : (q11EdgeS005G021082F03LogY ^ 2) = N3.frac (13449750123573669409) (73555144448416870821409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F03LogH0 = N3.frac (1065852075232851212664073268020017620428054213841846294996510128462715534938714196143261756571630139098999773144293556) (1065787107453637090096247885012710797819361282362178809343154477641766481554756450633704842340840735487780701920594255) := by simp only [q11EdgeS005G021082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082F03LogH1 = N3.frac (4830407897337224796684695172162370919771766460936011671591680287054971827014792006957719509189) (14489633803942261881566699646429232145363445109442360600359393055030204200779837199691345635695) := by simp only [q11EdgeS005G021082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (73555144448416870821409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14489633803942261881566699646429232145363445109442360600359393055030204200779837199691345635695 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1065787107453637090096247885012710797819361282362178809343154477641766481554756450633704842340840735487780701920594255 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13449750123573669409 : Int) * (4830407897337224796684695172162370919771766460936011671591680287054971827014792006957719509189 : Int) * (1065787107453637090096247885012710797819361282362178809343154477641766481554756450633704842340840735487780701920594255 : Int) = (64967779214122567825383007306822608692931479667485653355650820949053383957745509556914230789403611219071223699301 : Int) * 73555144448416870821409 * 14489633803942261881566699646429232145363445109442360600359393055030204200779837199691345635695 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082F03LogY ^ 2) * q11EdgeS005G021082F03LogH1) = N3.frac (64967779214122567825383007306822608692931479667485653355650820949053383957745509556914230789403611219071223699301) (1065787107453637090096247885012710797819361282362178809343154477641766481554756450633704842340840735487780701920594255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1065787107453637090096247885012710797819361282362178809343154477641766481554756450633704842340840735487780701920594255 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1065787107453637090096247885012710797819361282362178809343154477641766481554756450633704842340840735487780701920594255 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1065787107453637090096247885012710797819361282362178809343154477641766481554756450633704842340840735487780701920594255 + (64967779214122567825383007306822608692931479667485653355650820949053383957745509556914230789403611219071223699301 : Int) * 1) * (1065787107453637090096247885012710797819361282362178809343154477641766481554756450633704842340840735487780701920594255 : Int) = (1065852075232851212664073268020017620428054213841846294996510128462715534938714196143261756571630139098999773144293556 : Int) * 1 * 1065787107453637090096247885012710797819361282362178809343154477641766481554756450633704842340840735487780701920594255 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G021082F03LogY ^ 2) * q11EdgeS005G021082F03LogH1)) = N3.frac (1065852075232851212664073268020017620428054213841846294996510128462715534938714196143261756571630139098999773144293556) (1065787107453637090096247885012710797819361282362178809343154477641766481554756450633704842340840735487780701920594255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1065787107453637090096247885012710797819361282362178809343154477641766481554756450633704842340840735487780701920594255 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1065787107453637090096247885012710797819361282362178809343154477641766481554756450633704842340840735487780701920594255 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1065852075232851212664073268020017620428054213841846294996510128462715534938714196143261756571630139098999773144293556 : Int) * 1065787107453637090096247885012710797819361282362178809343154477641766481554756450633704842340840735487780701920594255 = (1065852075232851212664073268020017620428054213841846294996510128462715534938714196143261756571630139098999773144293556 : Int) * 1065787107453637090096247885012710797819361282362178809343154477641766481554756450633704842340840735487780701920594255 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G021082F03LogY ^ 2) * q11EdgeS005G021082F03LogH1)) = q11EdgeS005G021082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082F03LogY ^ 2) 0 5 q11EdgeS005G021082F03LogH1 q11EdgeS005G021082F03LogH0 q11EdgeS005G021082F03LogH1_exact hBridge32
theorem q11EdgeS005G021082F03LogP0_exact : (q11EdgeS005G021082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G021082F03LogP0 := by
  have hBridge1 : q11EdgeS005G021082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G021082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G021082F03LogP1_exact : (q11EdgeS005G021082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G021082F03LogP1 := by
  have hBridge1 : q11EdgeS005G021082F03LogP1 = N3.frac (13449750123573669409) (73555144448416870821409) := by simp only [q11EdgeS005G021082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082F03LogY = N3.frac (-3667390097) (271210516847) := by simp only [q11EdgeS005G021082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (271210516847 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (271210516847 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (73555144448416870821409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-3667390097 : Int) * (-3667390097 : Int) * (73555144448416870821409 : Int) = (13449750123573669409 : Int) * 271210516847 * 271210516847 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082F03LogY * q11EdgeS005G021082F03LogY) = N3.frac (13449750123573669409) (73555144448416870821409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F03LogY ^ 2) = (q11EdgeS005G021082F03LogY * q11EdgeS005G021082F03LogY) := pow_two q11EdgeS005G021082F03LogY
  have hBridge10 : (q11EdgeS005G021082F03LogY ^ 2) = N3.frac (13449750123573669409) (73555144448416870821409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (73555144448416870821409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (73555144448416870821409 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (13449750123573669409 : Int) * (73555144448416870821409 : Int) = (13449750123573669409 : Int) * 1 * 73555144448416870821409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082F03LogP0 * (q11EdgeS005G021082F03LogY ^ 2)) = N3.frac (13449750123573669409) (73555144448416870821409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (73555144448416870821409 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (73555144448416870821409 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13449750123573669409 : Int) * 73555144448416870821409 = (13449750123573669409 : Int) * 73555144448416870821409 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082F03LogP0 * (q11EdgeS005G021082F03LogY ^ 2)) = q11EdgeS005G021082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F03LogY ^ 2) 0 q11EdgeS005G021082F03LogP0 q11EdgeS005G021082F03LogP1 q11EdgeS005G021082F03LogP0_exact hBridge19
theorem q11EdgeS005G021082F03LogP2_exact : (q11EdgeS005G021082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G021082F03LogP2 := by
  have hBridge1 : q11EdgeS005G021082F03LogP2 = N3.frac (180895778386569935537847271204822409281) (5410359274827471211673964593056206214372745281) := by simp only [q11EdgeS005G021082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082F03LogP1 = N3.frac (13449750123573669409) (73555144448416870821409) := by simp only [q11EdgeS005G021082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082F03LogY = N3.frac (-3667390097) (271210516847) := by simp only [q11EdgeS005G021082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (271210516847 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (271210516847 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (73555144448416870821409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-3667390097 : Int) * (-3667390097 : Int) * (73555144448416870821409 : Int) = (13449750123573669409 : Int) * 271210516847 * 271210516847 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082F03LogY * q11EdgeS005G021082F03LogY) = N3.frac (13449750123573669409) (73555144448416870821409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F03LogY ^ 2) = (q11EdgeS005G021082F03LogY * q11EdgeS005G021082F03LogY) := pow_two q11EdgeS005G021082F03LogY
  have hBridge10 : (q11EdgeS005G021082F03LogY ^ 2) = N3.frac (13449750123573669409) (73555144448416870821409) := hBridge9.trans hBridge8
  have hInt11 : (73555144448416870821409 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (73555144448416870821409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5410359274827471211673964593056206214372745281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13449750123573669409 : Int) * (13449750123573669409 : Int) * (5410359274827471211673964593056206214372745281 : Int) = (180895778386569935537847271204822409281 : Int) * 73555144448416870821409 * 73555144448416870821409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082F03LogP1 * (q11EdgeS005G021082F03LogY ^ 2)) = N3.frac (180895778386569935537847271204822409281) (5410359274827471211673964593056206214372745281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5410359274827471211673964593056206214372745281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5410359274827471211673964593056206214372745281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (180895778386569935537847271204822409281 : Int) * 5410359274827471211673964593056206214372745281 = (180895778386569935537847271204822409281 : Int) * 5410359274827471211673964593056206214372745281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082F03LogP1 * (q11EdgeS005G021082F03LogY ^ 2)) = q11EdgeS005G021082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F03LogY ^ 2) 1 q11EdgeS005G021082F03LogP1 q11EdgeS005G021082F03LogP2 q11EdgeS005G021082F03LogP1_exact hBridge19
theorem q11EdgeS005G021082F03LogP3_exact : (q11EdgeS005G021082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G021082F03LogP3 := by
  have hBridge1 : q11EdgeS005G021082F03LogP3 = N3.frac (2433003017708724106325881955499439498624619281045187384929) (397959757977766596168255179023855612010869455960556206554992798520929) := by simp only [q11EdgeS005G021082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082F03LogP2 = N3.frac (180895778386569935537847271204822409281) (5410359274827471211673964593056206214372745281) := by simp only [q11EdgeS005G021082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082F03LogY = N3.frac (-3667390097) (271210516847) := by simp only [q11EdgeS005G021082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (271210516847 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (271210516847 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (73555144448416870821409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-3667390097 : Int) * (-3667390097 : Int) * (73555144448416870821409 : Int) = (13449750123573669409 : Int) * 271210516847 * 271210516847 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082F03LogY * q11EdgeS005G021082F03LogY) = N3.frac (13449750123573669409) (73555144448416870821409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F03LogY ^ 2) = (q11EdgeS005G021082F03LogY * q11EdgeS005G021082F03LogY) := pow_two q11EdgeS005G021082F03LogY
  have hBridge10 : (q11EdgeS005G021082F03LogY ^ 2) = N3.frac (13449750123573669409) (73555144448416870821409) := hBridge9.trans hBridge8
  have hInt11 : (5410359274827471211673964593056206214372745281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (73555144448416870821409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (397959757977766596168255179023855612010869455960556206554992798520929 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (180895778386569935537847271204822409281 : Int) * (13449750123573669409 : Int) * (397959757977766596168255179023855612010869455960556206554992798520929 : Int) = (2433003017708724106325881955499439498624619281045187384929 : Int) * 5410359274827471211673964593056206214372745281 * 73555144448416870821409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082F03LogP2 * (q11EdgeS005G021082F03LogY ^ 2)) = N3.frac (2433003017708724106325881955499439498624619281045187384929) (397959757977766596168255179023855612010869455960556206554992798520929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (397959757977766596168255179023855612010869455960556206554992798520929 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (397959757977766596168255179023855612010869455960556206554992798520929 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2433003017708724106325881955499439498624619281045187384929 : Int) * 397959757977766596168255179023855612010869455960556206554992798520929 = (2433003017708724106325881955499439498624619281045187384929 : Int) * 397959757977766596168255179023855612010869455960556206554992798520929 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082F03LogP2 * (q11EdgeS005G021082F03LogY ^ 2)) = q11EdgeS005G021082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F03LogY ^ 2) 2 q11EdgeS005G021082F03LogP2 q11EdgeS005G021082F03LogP3 q11EdgeS005G021082F03LogP2_exact hBridge19
theorem q11EdgeS005G021082F03LogP4_exact : (q11EdgeS005G021082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G021082F03LogP4 := by
  have hBridge1 : q11EdgeS005G021082F03LogP4 = N3.frac (32723282638083022630493776201282088785872659263072922254814063645673474936961) (29271987482711640164781211406927741707804939615035071919917965767737786264201691312507768961) := by simp only [q11EdgeS005G021082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082F03LogP3 = N3.frac (2433003017708724106325881955499439498624619281045187384929) (397959757977766596168255179023855612010869455960556206554992798520929) := by simp only [q11EdgeS005G021082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082F03LogY = N3.frac (-3667390097) (271210516847) := by simp only [q11EdgeS005G021082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (271210516847 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (271210516847 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (73555144448416870821409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-3667390097 : Int) * (-3667390097 : Int) * (73555144448416870821409 : Int) = (13449750123573669409 : Int) * 271210516847 * 271210516847 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082F03LogY * q11EdgeS005G021082F03LogY) = N3.frac (13449750123573669409) (73555144448416870821409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F03LogY ^ 2) = (q11EdgeS005G021082F03LogY * q11EdgeS005G021082F03LogY) := pow_two q11EdgeS005G021082F03LogY
  have hBridge10 : (q11EdgeS005G021082F03LogY ^ 2) = N3.frac (13449750123573669409) (73555144448416870821409) := hBridge9.trans hBridge8
  have hInt11 : (397959757977766596168255179023855612010869455960556206554992798520929 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (73555144448416870821409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (29271987482711640164781211406927741707804939615035071919917965767737786264201691312507768961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2433003017708724106325881955499439498624619281045187384929 : Int) * (13449750123573669409 : Int) * (29271987482711640164781211406927741707804939615035071919917965767737786264201691312507768961 : Int) = (32723282638083022630493776201282088785872659263072922254814063645673474936961 : Int) * 397959757977766596168255179023855612010869455960556206554992798520929 * 73555144448416870821409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082F03LogP3 * (q11EdgeS005G021082F03LogY ^ 2)) = N3.frac (32723282638083022630493776201282088785872659263072922254814063645673474936961) (29271987482711640164781211406927741707804939615035071919917965767737786264201691312507768961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29271987482711640164781211406927741707804939615035071919917965767737786264201691312507768961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (29271987482711640164781211406927741707804939615035071919917965767737786264201691312507768961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (32723282638083022630493776201282088785872659263072922254814063645673474936961 : Int) * 29271987482711640164781211406927741707804939615035071919917965767737786264201691312507768961 = (32723282638083022630493776201282088785872659263072922254814063645673474936961 : Int) * 29271987482711640164781211406927741707804939615035071919917965767737786264201691312507768961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082F03LogP3 * (q11EdgeS005G021082F03LogY ^ 2)) = q11EdgeS005G021082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F03LogY ^ 2) 3 q11EdgeS005G021082F03LogP3 q11EdgeS005G021082F03LogP4 q11EdgeS005G021082F03LogP3_exact hBridge19
theorem q11EdgeS005G021082F03LogP5_exact : (q11EdgeS005G021082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G021082F03LogP5 := by
  have hBridge1 : q11EdgeS005G021082F03LogP5 = N3.frac (440119974705293244320224498499297236377055480501929221443360308694348779247730514770265729126049) (2153105267583105232517672494975173328928002590630664261299301975033871679908598890169100691597658051490466064486049) := by simp only [q11EdgeS005G021082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082F03LogP4 = N3.frac (32723282638083022630493776201282088785872659263072922254814063645673474936961) (29271987482711640164781211406927741707804939615035071919917965767737786264201691312507768961) := by simp only [q11EdgeS005G021082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082F03LogY = N3.frac (-3667390097) (271210516847) := by simp only [q11EdgeS005G021082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (271210516847 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (271210516847 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (73555144448416870821409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-3667390097 : Int) * (-3667390097 : Int) * (73555144448416870821409 : Int) = (13449750123573669409 : Int) * 271210516847 * 271210516847 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082F03LogY * q11EdgeS005G021082F03LogY) = N3.frac (13449750123573669409) (73555144448416870821409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F03LogY ^ 2) = (q11EdgeS005G021082F03LogY * q11EdgeS005G021082F03LogY) := pow_two q11EdgeS005G021082F03LogY
  have hBridge10 : (q11EdgeS005G021082F03LogY ^ 2) = N3.frac (13449750123573669409) (73555144448416870821409) := hBridge9.trans hBridge8
  have hInt11 : (29271987482711640164781211406927741707804939615035071919917965767737786264201691312507768961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (73555144448416870821409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2153105267583105232517672494975173328928002590630664261299301975033871679908598890169100691597658051490466064486049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (32723282638083022630493776201282088785872659263072922254814063645673474936961 : Int) * (13449750123573669409 : Int) * (2153105267583105232517672494975173328928002590630664261299301975033871679908598890169100691597658051490466064486049 : Int) = (440119974705293244320224498499297236377055480501929221443360308694348779247730514770265729126049 : Int) * 29271987482711640164781211406927741707804939615035071919917965767737786264201691312507768961 * 73555144448416870821409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082F03LogP4 * (q11EdgeS005G021082F03LogY ^ 2)) = N3.frac (440119974705293244320224498499297236377055480501929221443360308694348779247730514770265729126049) (2153105267583105232517672494975173328928002590630664261299301975033871679908598890169100691597658051490466064486049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2153105267583105232517672494975173328928002590630664261299301975033871679908598890169100691597658051490466064486049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2153105267583105232517672494975173328928002590630664261299301975033871679908598890169100691597658051490466064486049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (440119974705293244320224498499297236377055480501929221443360308694348779247730514770265729126049 : Int) * 2153105267583105232517672494975173328928002590630664261299301975033871679908598890169100691597658051490466064486049 = (440119974705293244320224498499297236377055480501929221443360308694348779247730514770265729126049 : Int) * 2153105267583105232517672494975173328928002590630664261299301975033871679908598890169100691597658051490466064486049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082F03LogP4 * (q11EdgeS005G021082F03LogY ^ 2)) = q11EdgeS005G021082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F03LogY ^ 2) 4 q11EdgeS005G021082F03LogP4 q11EdgeS005G021082F03LogP5 q11EdgeS005G021082F03LogP4_exact hBridge19
theorem q11EdgeS005G021082F03LogP6_exact : (q11EdgeS005G021082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G021082F03LogP6 := by
  have hBridge1 : q11EdgeS005G021082F03LogP6 = N3.frac (5919503684179758067325289024719412115177275255766405366504882309220378098354807964333151836055286331854721616335041) (158371968969722563983699440899105956453225394476649086539439257913139261332304116901481688858109536656108598764578950080840490810051023041) := by simp only [q11EdgeS005G021082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082F03LogP5 = N3.frac (440119974705293244320224498499297236377055480501929221443360308694348779247730514770265729126049) (2153105267583105232517672494975173328928002590630664261299301975033871679908598890169100691597658051490466064486049) := by simp only [q11EdgeS005G021082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082F03LogY = N3.frac (-3667390097) (271210516847) := by simp only [q11EdgeS005G021082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (271210516847 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (271210516847 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (73555144448416870821409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-3667390097 : Int) * (-3667390097 : Int) * (73555144448416870821409 : Int) = (13449750123573669409 : Int) * 271210516847 * 271210516847 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082F03LogY * q11EdgeS005G021082F03LogY) = N3.frac (13449750123573669409) (73555144448416870821409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F03LogY ^ 2) = (q11EdgeS005G021082F03LogY * q11EdgeS005G021082F03LogY) := pow_two q11EdgeS005G021082F03LogY
  have hBridge10 : (q11EdgeS005G021082F03LogY ^ 2) = N3.frac (13449750123573669409) (73555144448416870821409) := hBridge9.trans hBridge8
  have hInt11 : (2153105267583105232517672494975173328928002590630664261299301975033871679908598890169100691597658051490466064486049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (73555144448416870821409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (158371968969722563983699440899105956453225394476649086539439257913139261332304116901481688858109536656108598764578950080840490810051023041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (440119974705293244320224498499297236377055480501929221443360308694348779247730514770265729126049 : Int) * (13449750123573669409 : Int) * (158371968969722563983699440899105956453225394476649086539439257913139261332304116901481688858109536656108598764578950080840490810051023041 : Int) = (5919503684179758067325289024719412115177275255766405366504882309220378098354807964333151836055286331854721616335041 : Int) * 2153105267583105232517672494975173328928002590630664261299301975033871679908598890169100691597658051490466064486049 * 73555144448416870821409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082F03LogP5 * (q11EdgeS005G021082F03LogY ^ 2)) = N3.frac (5919503684179758067325289024719412115177275255766405366504882309220378098354807964333151836055286331854721616335041) (158371968969722563983699440899105956453225394476649086539439257913139261332304116901481688858109536656108598764578950080840490810051023041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (158371968969722563983699440899105956453225394476649086539439257913139261332304116901481688858109536656108598764578950080840490810051023041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (158371968969722563983699440899105956453225394476649086539439257913139261332304116901481688858109536656108598764578950080840490810051023041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5919503684179758067325289024719412115177275255766405366504882309220378098354807964333151836055286331854721616335041 : Int) * 158371968969722563983699440899105956453225394476649086539439257913139261332304116901481688858109536656108598764578950080840490810051023041 = (5919503684179758067325289024719412115177275255766405366504882309220378098354807964333151836055286331854721616335041 : Int) * 158371968969722563983699440899105956453225394476649086539439257913139261332304116901481688858109536656108598764578950080840490810051023041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082F03LogP5 * (q11EdgeS005G021082F03LogY ^ 2)) = q11EdgeS005G021082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F03LogY ^ 2) 5 q11EdgeS005G021082F03LogP5 q11EdgeS005G021082F03LogP6 q11EdgeS005G021082F03LogP5_exact hBridge19
def q11EdgeS005G021082F03LogPositive : QI := ⟨((3018755873335 : Rat) / 1099511627776), ((3018755873337 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G021082F03LogPositive_exact : logPos q11EdgeS005G021082F03LogArgument q11EdgeS005G021082F03LogK = q11EdgeS005G021082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G021082F03LogArgument q11EdgeS005G021082F03LogK q11EdgeS005G021082F03LogDown q11EdgeS005G021082F03LogUp q11EdgeS005G021082F03LogY q11EdgeS005G021082F03LogH0 q11EdgeS005G021082F03LogP6 q11EdgeS005G021082F03LogPositive
    q11EdgeS005G021082F03LogDown_exact q11EdgeS005G021082F03LogUp_exact q11EdgeS005G021082F03LogY_exact q11EdgeS005G021082F03LogH0_exact q11EdgeS005G021082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082F03LogDown = N3.frac (133771563375) (137438953472) := by simp only [q11EdgeS005G021082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G021082F03LogUp = N3.frac (1070172507001) (1099511627776) := by simp only [q11EdgeS005G021082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G021082F03LogY = N3.frac (-3667390097) (271210516847) := by simp only [q11EdgeS005G021082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G021082F03LogH0 = N3.frac (1065852075232851212664073268020017620428054213841846294996510128462715534938714196143261756571630139098999773144293556) (1065787107453637090096247885012710797819361282362178809343154477641766481554756450633704842340840735487780701920594255) := by simp only [q11EdgeS005G021082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G021082F03LogP6 = N3.frac (5919503684179758067325289024719412115177275255766405366504882309220378098354807964333151836055286331854721616335041) (158371968969722563983699440899105956453225394476649086539439257913139261332304116901481688858109536656108598764578950080840490810051023041) := by simp only [q11EdgeS005G021082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 137438953472 < (133771563375 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G021082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (271210516847 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-3667390097 : Int) * 1 < (0 : Int) * 271210516847 := by decide +kernel
  have hBridge16 : q11EdgeS005G021082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G021082F03LogY) = N3.frac (3667390097) (271210516847) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-3667390097) (271210516847))
  have hInt18 : (271210516847 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1065787107453637090096247885012710797819361282362178809343154477641766481554756450633704842340840735487780701920594255 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (289052672261370041294972493869727920641126693932867219926987998462585793176546189107574330969706065208152618820876813451928913985 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-3667390097 : Int) * (1065852075232851212664073268020017620428054213841846294996510128462715534938714196143261756571630139098999773144293556 : Int) * (289052672261370041294972493869727920641126693932867219926987998462585793176546189107574330969706065208152618820876813451928913985 : Int) = (-3908895345575857506398663290819039418923350924822707426466341894684360786562297944849113759329621043278404270634628739335314932 : Int) * 271210516847 * 1065787107453637090096247885012710797819361282362178809343154477641766481554756450633704842340840735487780701920594255 := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082F03LogY * q11EdgeS005G021082F03LogH0) = N3.frac (-3908895345575857506398663290819039418923350924822707426466341894684360786562297944849113759329621043278404270634628739335314932) (289052672261370041294972493869727920641126693932867219926987998462585793176546189107574330969706065208152618820876813451928913985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (289052672261370041294972493869727920641126693932867219926987998462585793176546189107574330969706065208152618820876813451928913985 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (289052672261370041294972493869727920641126693932867219926987998462585793176546189107574330969706065208152618820876813451928913985 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-3908895345575857506398663290819039418923350924822707426466341894684360786562297944849113759329621043278404270634628739335314932 : Int) * (289052672261370041294972493869727920641126693932867219926987998462585793176546189107574330969706065208152618820876813451928913985 : Int) = (-7817790691151715012797326581638078837846701849645414852932683789368721573124595889698227518659242086556808541269257478670629864 : Int) * 1 * 289052672261370041294972493869727920641126693932867219926987998462585793176546189107574330969706065208152618820876813451928913985 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G021082F03LogY * q11EdgeS005G021082F03LogH0)) = N3.frac (-7817790691151715012797326581638078837846701849645414852932683789368721573124595889698227518659242086556808541269257478670629864) (289052672261370041294972493869727920641126693932867219926987998462585793176546189107574330969706065208152618820876813451928913985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (271210516847 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (158371968969722563983699440899105956453225394476649086539439257913139261332304116901481688858109536656108598764578950080840490810051023041 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (42952143558355502672217152649351456829895534216197457833011751788184633698222001362236757015314328683842905170702402727761361944759091661390715671727 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3667390097 : Int) * (5919503684179758067325289024719412115177275255766405366504882309220378098354807964333151836055286331854721616335041 : Int) * (42952143558355502672217152649351456829895534216197457833011751788184633698222001362236757015314328683842905170702402727761361944759091661390715671727 : Int) = (21709129190515860303964624246918760194862962672440857186407660882985306428502114720732130252346524637943461698438962797488977 : Int) * 271210516847 * 158371968969722563983699440899105956453225394476649086539439257913139261332304116901481688858109536656108598764578950080840490810051023041 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G021082F03LogY) * q11EdgeS005G021082F03LogP6) = N3.frac (21709129190515860303964624246918760194862962672440857186407660882985306428502114720732130252346524637943461698438962797488977) (42952143558355502672217152649351456829895534216197457833011751788184633698222001362236757015314328683842905170702402727761361944759091661390715671727) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (271210516847 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (271210516847 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (73555144448416870821409 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-3667390097 : Int) * (-3667390097 : Int) * (73555144448416870821409 : Int) = (13449750123573669409 : Int) * 271210516847 * 271210516847 := by decide +kernel
  have hBridge37 : (q11EdgeS005G021082F03LogY * q11EdgeS005G021082F03LogY) = N3.frac (13449750123573669409) (73555144448416870821409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G021082F03LogY ^ 2) = (q11EdgeS005G021082F03LogY * q11EdgeS005G021082F03LogY) := pow_two q11EdgeS005G021082F03LogY
  have hBridge39 : (q11EdgeS005G021082F03LogY ^ 2) = N3.frac (13449750123573669409) (73555144448416870821409) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (73555144448416870821409 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (73555144448416870821409 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 73555144448416870821409 - (13449750123573669409 : Int) * 1) * (73555144448416870821409 : Int) = (73541694698293297152000 : Int) * 1 * 73555144448416870821409 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G021082F03LogY ^ 2)) = N3.frac (73541694698293297152000) (73555144448416870821409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (42952143558355502672217152649351456829895534216197457833011751788184633698222001362236757015314328683842905170702402727761361944759091661390715671727 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (73555144448416870821409 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (42944289646811125579132866543848778077750384658763503977867189633220850515775733828563528399954413549976888689124785482485576684872441597794451456000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (73541694698293297152000 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (21709129190515860303964624246918760194862962672440857186407660882985306428502114720732130252346524637943461698438962797488977 : Int) * 73555144448416870821409 * (42944289646811125579132866543848778077750384658763503977867189633220850515775733828563528399954413549976888689124785482485576684872441597794451456000 : Int) = (21709129190515860303964624246918760194862962672440857186407660882985306428502114720732130252346524637943461698438962797488977 : Int) * 42952143558355502672217152649351456829895534216197457833011751788184633698222001362236757015314328683842905170702402727761361944759091661390715671727 * (73541694698293297152000 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G021082F03LogY) * q11EdgeS005G021082F03LogP6) / ((1 : Rat) - (q11EdgeS005G021082F03LogY ^ 2))) = N3.frac (21709129190515860303964624246918760194862962672440857186407660882985306428502114720732130252346524637943461698438962797488977) (42944289646811125579132866543848778077750384658763503977867189633220850515775733828563528399954413549976888689124785482485576684872441597794451456000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (42944289646811125579132866543848778077750384658763503977867189633220850515775733828563528399954413549976888689124785482485576684872441597794451456000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (21472144823405562789566433271924389038875192329381751988933594816610425257887866914281764199977206774988444344562392741242788342436220798897225728000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (21709129190515860303964624246918760194862962672440857186407660882985306428502114720732130252346524637943461698438962797488977 : Int) * (21472144823405562789566433271924389038875192329381751988933594816610425257887866914281764199977206774988444344562392741242788342436220798897225728000 : Int) = (21709129190515860303964624246918760194862962672440857186407660882985306428502114720732130252346524637943461698438962797488977 : Int) * 1 * 42944289646811125579132866543848778077750384658763503977867189633220850515775733828563528399954413549976888689124785482485576684872441597794451456000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G021082F03LogY) * q11EdgeS005G021082F03LogP6) / ((1 : Rat) - (q11EdgeS005G021082F03LogY ^ 2)))) = N3.frac (21709129190515860303964624246918760194862962672440857186407660882985306428502114720732130252346524637943461698438962797488977) (21472144823405562789566433271924389038875192329381751988933594816610425257887866914281764199977206774988444344562392741242788342436220798897225728000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS005G021082F03LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G021082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G021082F03LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G021082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((1070172507001 : Int) * 137438953472 - (133771563375 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge71 : (q11EdgeS005G021082F03LogUp - q11EdgeS005G021082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1070172507000 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (133771563375 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 137438953472 * (1070172507000 : Int) = (1 : Int) * 1099511627776 * (133771563375 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G021082F03LogUp - q11EdgeS005G021082F03LogDown) / q11EdgeS005G021082F03LogDown) = N3.frac (1) (1070172507000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (289052672261370041294972493869727920641126693932867219926987998462585793176546189107574330969706065208152618820876813451928913985 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (21472144823405562789566433271924389038875192329381751988933594816610425257887866914281764199977206774988444344562392741242788342436220798897225728000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (708580779172383572055692297973504838282881346869597815634808628948144033510299608171298218599247823574618663370558960461012015300395286363608449024000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-7817790691151715012797326581638078837846701849645414852932683789368721573124595889698227518659242086556808541269257478670629864 : Int) * 21472144823405562789566433271924389038875192329381751988933594816610425257887866914281764199977206774988444344562392741242788342436220798897225728000 - (21709129190515860303964624246918760194862962672440857186407660882985306428502114720732130252346524637943461698438962797488977 : Int) * 289052672261370041294972493869727920641126693932867219926987998462585793176546189107574330969706065208152618820876813451928913985) * (708580779172383572055692297973504838282881346869597815634808628948144033510299608171298218599247823574618663370558960461012015300395286363608449024000 : Int) = (-19164452540794625707163751868949842558849535471625045190253901596759921051101609011145509689931456439662587038222597980010127335612650404344228713841 : Int) * 289052672261370041294972493869727920641126693932867219926987998462585793176546189107574330969706065208152618820876813451928913985 * 21472144823405562789566433271924389038875192329381751988933594816610425257887866914281764199977206774988444344562392741242788342436220798897225728000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G021082F03LogY * q11EdgeS005G021082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082F03LogY) * q11EdgeS005G021082F03LogP6) / ((1 : Rat) - (q11EdgeS005G021082F03LogY ^ 2))))) = N3.frac (-19164452540794625707163751868949842558849535471625045190253901596759921051101609011145509689931456439662587038222597980010127335612650404344228713841) (708580779172383572055692297973504838282881346869597815634808628948144033510299608171298218599247823574618663370558960461012015300395286363608449024000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G021082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (708580779172383572055692297973504838282881346869597815634808628948144033510299608171298218599247823574618663370558960461012015300395286363608449024000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (2703021160783323562834519569295901635295415294149771940745577350418640264550398285565560221096984190271830228311763612598465024186688561872896000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-19164452540794625707163751868949842558849535471625045190253901596759921051101609011145509689931456439662587038222597980010127335612650404344228713841 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 708580779172383572055692297973504838282881346869597815634808628948144033510299608171298218599247823574618663370558960461012015300395286363608449024000) * (2703021160783323562834519569295901635295415294149771940745577350418640264550398285565560221096984190271830228311763612598465024186688561872896000000000000000000000 : Int) = (7421259401658756012917453762160483875691845592187680589158000012540628979654912203949906471137401694856346530549167837846222652607207106010073405639315125692430903 : Int) * 708580779172383572055692297973504838282881346869597815634808628948144033510299608171298218599247823574618663370558960461012015300395286363608449024000 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G021082F03LogY * q11EdgeS005G021082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082F03LogY) * q11EdgeS005G021082F03LogP6) / ((1 : Rat) - (q11EdgeS005G021082F03LogY ^ 2))))) + ((q11EdgeS005G021082F03LogK : Rat) * L2.lo)) = N3.frac (7421259401658756012917453762160483875691845592187680589158000012540628979654912203949906471137401694856346530549167837846222652607207106010073405639315125692430903) (2703021160783323562834519569295901635295415294149771940745577350418640264550398285565560221096984190271830228311763612598465024186688561872896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (289052672261370041294972493869727920641126693932867219926987998462585793176546189107574330969706065208152618820876813451928913985 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (21472144823405562789566433271924389038875192329381751988933594816610425257887866914281764199977206774988444344562392741242788342436220798897225728000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (708580779172383572055692297973504838282881346869597815634808628948144033510299608171298218599247823574618663370558960461012015300395286363608449024000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-7817790691151715012797326581638078837846701849645414852932683789368721573124595889698227518659242086556808541269257478670629864 : Int) * 21472144823405562789566433271924389038875192329381751988933594816610425257887866914281764199977206774988444344562392741242788342436220798897225728000 + (21709129190515860303964624246918760194862962672440857186407660882985306428502114720732130252346524637943461698438962797488977 : Int) * 289052672261370041294972493869727920641126693932867219926987998462585793176546189107574330969706065208152618820876813451928913985) * (708580779172383572055692297973504838282881346869597815634808628948144033510299608171298218599247823574618663370558960461012015300395286363608449024000 : Int) = (-19164452540794625707162319066423268512069473806424748552081040641223539954527306105527232659707175300091018717625943109384023067140553432799594441359 : Int) * 289052672261370041294972493869727920641126693932867219926987998462585793176546189107574330969706065208152618820876813451928913985 * 21472144823405562789566433271924389038875192329381751988933594816610425257887866914281764199977206774988444344562392741242788342436220798897225728000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G021082F03LogY * q11EdgeS005G021082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082F03LogY) * q11EdgeS005G021082F03LogP6) / ((1 : Rat) - (q11EdgeS005G021082F03LogY ^ 2))))) = N3.frac (-19164452540794625707162319066423268512069473806424748552081040641223539954527306105527232659707175300091018717625943109384023067140553432799594441359) (708580779172383572055692297973504838282881346869597815634808628948144033510299608171298218599247823574618663370558960461012015300395286363608449024000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (708580779172383572055692297973504838282881346869597815634808628948144033510299608171298218599247823574618663370558960461012015300395286363608449024000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1070172507000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (708580779172383572055692297973504838282881346869597815634808628948144033510299608171298218599247823574618663370558960461012015300395286363608449024000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-19164452540794625707162319066423268512069473806424748552081040641223539954527306105527232659707175300091018717625943109384023067140553432799594441359 : Int) * 1070172507000 + (1 : Int) * 708580779172383572055692297973504838282881346869597815634808628948144033510299608171298218599247823574618663370558960461012015300395286363608449024000) * (708580779172383572055692297973504838282881346869597815634808628948144033510299608171298218599247823574618663370558960461012015300395286363608449024000 : Int) = (-19164452540132507427597524030948027791861451457853163217129431932371885041897277166173906880266928272142236041998285013164065736036165404168996022927 : Int) * 708580779172383572055692297973504838282881346869597815634808628948144033510299608171298218599247823574618663370558960461012015300395286363608449024000 * 1070172507000 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G021082F03LogY * q11EdgeS005G021082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082F03LogY) * q11EdgeS005G021082F03LogP6) / ((1 : Rat) - (q11EdgeS005G021082F03LogY ^ 2))))) + ((q11EdgeS005G021082F03LogUp - q11EdgeS005G021082F03LogDown) / q11EdgeS005G021082F03LogDown)) = N3.frac (-19164452540132507427597524030948027791861451457853163217129431932371885041897277166173906880266928272142236041998285013164065736036165404168996022927) (708580779172383572055692297973504838282881346869597815634808628948144033510299608171298218599247823574618663370558960461012015300395286363608449024000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G021082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (708580779172383572055692297973504838282881346869597815634808628948144033510299608171298218599247823574618663370558960461012015300395286363608449024000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (2703021160783323562834519569295901635295415294149771940745577350418640264550398285565560221096984190271830228311763612598465024186688561872896000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-19164452540132507427597524030948027791861451457853163217129431932371885041897277166173906880266928272142236041998285013164065736036165404168996022927 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 708580779172383572055692297973504838282881346869597815634808628948144033510299608171298218599247823574618663370558960461012015300395286363608449024000) * (2703021160783323562834519569295901635295415294149771940745577350418640264550398285565560221096984190271830228311763612598465024186688561872896000000000000000000000 : Int) = (7421259401661281793718847465448338448198600861069157568704569817883747369821170315372499316839404130922804446315392905981081875984658891448684553527939626521953737 : Int) * 708580779172383572055692297973504838282881346869597815634808628948144033510299608171298218599247823574618663370558960461012015300395286363608449024000 * 125000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G021082F03LogY * q11EdgeS005G021082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082F03LogY) * q11EdgeS005G021082F03LogP6) / ((1 : Rat) - (q11EdgeS005G021082F03LogY ^ 2))))) + ((q11EdgeS005G021082F03LogUp - q11EdgeS005G021082F03LogDown) / q11EdgeS005G021082F03LogDown)) + ((q11EdgeS005G021082F03LogK : Rat) * L2.hi)) = N3.frac (7421259401661281793718847465448338448198600861069157568704569817883747369821170315372499316839404130922804446315392905981081875984658891448684553527939626521953737) (2703021160783323562834519569295901635295415294149771940745577350418640264550398285565560221096984190271830228311763612598465024186688561872896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2703021160783323562834519569295901635295415294149771940745577350418640264550398285565560221096984190271830228311763612598465024186688561872896000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (3018755873335 : Int) * 2703021160783323562834519569295901635295415294149771940745577350418640264550398285565560221096984190271830228311763612598465024186688561872896000000000000000000000 ≤ (7421259401658756012917453762160483875691845592187680589158000012540628979654912203949906471137401694856346530549167837846222652607207106010073405639315125692430903 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (7421259401658756012917453762160483875691845592187680589158000012540628979654912203949906471137401694856346530549167837846222652607207106010073405639315125692430903 : Int) * 1099511627776 < ((3018755873335 : Int)+1) * 2703021160783323562834519569295901635295415294149771940745577350418640264550398285565560221096984190271830228311763612598465024186688561872896000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G021082F03LogY * q11EdgeS005G021082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082F03LogY) * q11EdgeS005G021082F03LogP6) / ((1 : Rat) - (q11EdgeS005G021082F03LogY ^ 2))))) + ((q11EdgeS005G021082F03LogK : Rat) * L2.lo))) = N3.frac (3018755873335) 1099511627776 := root129_rdn_cert (3018755873335 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2703021160783323562834519569295901635295415294149771940745577350418640264550398285565560221096984190271830228311763612598465024186688561872896000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((3018755873337 : Int)-1) * 2703021160783323562834519569295901635295415294149771940745577350418640264550398285565560221096984190271830228311763612598465024186688561872896000000000000000000000 < (7421259401661281793718847465448338448198600861069157568704569817883747369821170315372499316839404130922804446315392905981081875984658891448684553527939626521953737 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (7421259401661281793718847465448338448198600861069157568704569817883747369821170315372499316839404130922804446315392905981081875984658891448684553527939626521953737 : Int) * 1099511627776 ≤ (3018755873337 : Int) * 2703021160783323562834519569295901635295415294149771940745577350418640264550398285565560221096984190271830228311763612598465024186688561872896000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G021082F03LogY * q11EdgeS005G021082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082F03LogY) * q11EdgeS005G021082F03LogP6) / ((1 : Rat) - (q11EdgeS005G021082F03LogY ^ 2))))) + ((q11EdgeS005G021082F03LogUp - q11EdgeS005G021082F03LogDown) / q11EdgeS005G021082F03LogDown)) + ((q11EdgeS005G021082F03LogK : Rat) * L2.hi))) = N3.frac (3018755873337) 1099511627776 := root129_rup_cert (3018755873337 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G021082F03LogPositive.lo = N3.frac (3018755873335) (1099511627776) := by simp only [q11EdgeS005G021082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G021082F03LogPositive.hi = N3.frac (3018755873337) (1099511627776) := by simp only [q11EdgeS005G021082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (3018755873335 : Int) * 1099511627776 = (3018755873335 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G021082F03LogY * q11EdgeS005G021082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082F03LogY) * q11EdgeS005G021082F03LogP6) / ((1 : Rat) - (q11EdgeS005G021082F03LogY ^ 2))))) + ((q11EdgeS005G021082F03LogK : Rat) * L2.lo))) = q11EdgeS005G021082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (3018755873337 : Int) * 1099511627776 = (3018755873337 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G021082F03LogY * q11EdgeS005G021082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082F03LogY) * q11EdgeS005G021082F03LogP6) / ((1 : Rat) - (q11EdgeS005G021082F03LogY ^ 2))))) + ((q11EdgeS005G021082F03LogUp - q11EdgeS005G021082F03LogDown) / q11EdgeS005G021082F03LogDown)) + ((q11EdgeS005G021082F03LogK : Rat) * L2.hi))) = q11EdgeS005G021082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G021082F03LogValue : QI := ⟨((3018755873335 : Rat) / 1099511627776), ((3018755873337 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G021082F03LogValue_exact : logI q11EdgeS005G021082F03LogArgument = q11EdgeS005G021082F03LogValue := by
  refine q11LogI082_exact q11EdgeS005G021082F03LogArgument q11EdgeS005G021082F03LogK q11EdgeS005G021082F03LogPositive q11EdgeS005G021082F03LogValue q11EdgeS005G021082F03LogK_exact q11EdgeS005G021082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082F03LogArgument = N3.frac (10519016338901110371290142275856168322065748921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (675462408030653980970098047889188498025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 675462408030653980970098047889188498025000000 < (10519016338901110371290142275856168322065748921 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G021082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082F03LogPositive.lo = N3.frac (3018755873335) (1099511627776) := by simp only [q11EdgeS005G021082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G021082F03LogPositive.hi = N3.frac (3018755873337) (1099511627776) := by simp only [q11EdgeS005G021082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G021082F03LogValue.lo = N3.frac (3018755873335) (1099511627776) := by simp only [q11EdgeS005G021082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G021082F03LogValue.hi = N3.frac (3018755873337) (1099511627776) := by simp only [q11EdgeS005G021082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3018755873335 : Int) * 1099511627776 = (3018755873335 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G021082F03LogPositive.lo = q11EdgeS005G021082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3018755873337 : Int) * 1099511627776 = (3018755873337 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G021082F03LogPositive.hi = q11EdgeS005G021082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G021082F03AtanMagnitude : Rat := ((99843161850962289296661 : Rat) / 23459739352850000000000)
def q11EdgeS005G021082F03AtanReduced : Rat := ((23459739352850000000000 : Rat) / 99843161850962289296661)
def q11EdgeS005G021082F03AtanRatio : Rat := ((-6004204439562289296661 : Rat) / 422832386756699157186644)
def q11EdgeS005G021082F03AtanDown : Rat := ((-15613024933 : Rat) / 1099511627776)
def q11EdgeS005G021082F03AtanUp : Rat := ((-3903256233 : Rat) / 274877906944)
def q11EdgeS005G021082F03AtanIndex : Nat := 1
theorem q11EdgeS005G021082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G021082F03AtanArgument = q11EdgeS005G021082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G021082F03AtanArgument = N3.frac (99843161850962289296661) (23459739352850000000000) := by simp only [q11EdgeS005G021082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 23459739352850000000000 ≤ (99843161850962289296661 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G021082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G021082F03AtanMagnitude = N3.frac (99843161850962289296661) (23459739352850000000000) := by simp only [q11EdgeS005G021082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (99843161850962289296661 : Int) * 23459739352850000000000 = (99843161850962289296661 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G021082F03AtanArgument = q11EdgeS005G021082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G021082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G021082F03AtanMagnitude = q11EdgeS005G021082F03AtanReduced := by
  have hBridge1 : q11EdgeS005G021082F03AtanMagnitude = N3.frac (99843161850962289296661) (23459739352850000000000) := by simp only [q11EdgeS005G021082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 23459739352850000000000 < (99843161850962289296661 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G021082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (99843161850962289296661 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (99843161850962289296661 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 23459739352850000000000 * (99843161850962289296661 : Int) = (23459739352850000000000 : Int) * 1 * (99843161850962289296661 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G021082F03AtanMagnitude) = N3.frac (23459739352850000000000) (99843161850962289296661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G021082F03AtanReduced = N3.frac (23459739352850000000000) (99843161850962289296661) := by simp only [q11EdgeS005G021082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (99843161850962289296661 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (99843161850962289296661 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (23459739352850000000000 : Int) * 99843161850962289296661 = (23459739352850000000000 : Int) * 99843161850962289296661 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G021082F03AtanMagnitude) = q11EdgeS005G021082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G021082F03AtanIndex_exact : atIdx q11EdgeS005G021082F03AtanReduced = q11EdgeS005G021082F03AtanIndex := by
  have hBridge1 : q11EdgeS005G021082F03AtanReduced = N3.frac (23459739352850000000000) (99843161850962289296661) := by simp only [q11EdgeS005G021082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (99843161850962289296661 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 99843161850962289296661 ≤ (23459739352850000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G021082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (99843161850962289296661 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (23459739352850000000000 : Int) * 8 < (3 : Int) * 99843161850962289296661 := by decide +kernel
  have hBridge25 : q11EdgeS005G021082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G021082F03AtanIndex]
theorem q11EdgeS005G021082F03AtanRatio_exact : (q11EdgeS005G021082F03AtanReduced - (q11EdgeS005G021082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G021082F03AtanReduced * ((q11EdgeS005G021082F03AtanIndex : Rat) / 4)) = q11EdgeS005G021082F03AtanRatio := by
  have hBridge1 : q11EdgeS005G021082F03AtanReduced = N3.frac (23459739352850000000000) (99843161850962289296661) := by simp only [q11EdgeS005G021082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G021082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G021082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G021082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G021082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (99843161850962289296661 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (399372647403849157186644 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((23459739352850000000000 : Int) * 4 - (1 : Int) * 99843161850962289296661) * (399372647403849157186644 : Int) = (-6004204439562289296661 : Int) * 99843161850962289296661 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G021082F03AtanReduced - ((q11EdgeS005G021082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-6004204439562289296661) (399372647403849157186644) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (99843161850962289296661 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (99843161850962289296661 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (23459739352850000000000 : Int) * (1 : Int) * (99843161850962289296661 : Int) = (5864934838212500000000 : Int) * 99843161850962289296661 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082F03AtanReduced * ((q11EdgeS005G021082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (5864934838212500000000) (99843161850962289296661) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (99843161850962289296661 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (99843161850962289296661 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 99843161850962289296661 + (5864934838212500000000 : Int) * 1) * (99843161850962289296661 : Int) = (105708096689174789296661 : Int) * 1 * 99843161850962289296661 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G021082F03AtanReduced * ((q11EdgeS005G021082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (105708096689174789296661) (99843161850962289296661) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (399372647403849157186644 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (99843161850962289296661 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (422832386756699157186644 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (105708096689174789296661 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-6004204439562289296661 : Int) * 99843161850962289296661 * (422832386756699157186644 : Int) = (-6004204439562289296661 : Int) * 399372647403849157186644 * (105708096689174789296661 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G021082F03AtanReduced - ((q11EdgeS005G021082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G021082F03AtanReduced * ((q11EdgeS005G021082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-6004204439562289296661) (422832386756699157186644) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G021082F03AtanRatio = N3.frac (-6004204439562289296661) (422832386756699157186644) := by simp only [q11EdgeS005G021082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (422832386756699157186644 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (422832386756699157186644 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-6004204439562289296661 : Int) * 422832386756699157186644 = (-6004204439562289296661 : Int) * 422832386756699157186644 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G021082F03AtanReduced - ((q11EdgeS005G021082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G021082F03AtanReduced * ((q11EdgeS005G021082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G021082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G021082F03AtanDown_exact : rdn q11EdgeS005G021082F03AtanRatio = q11EdgeS005G021082F03AtanDown := by
  have hBridge1 : q11EdgeS005G021082F03AtanRatio = N3.frac (-6004204439562289296661) (422832386756699157186644) := by simp only [q11EdgeS005G021082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (422832386756699157186644 : Nat) := by decide +kernel
  have hInt3 : (-15613024933 : Int) * 422832386756699157186644 ≤ (-6004204439562289296661 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-6004204439562289296661 : Int) * 1099511627776 < ((-15613024933 : Int)+1) * 422832386756699157186644 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G021082F03AtanRatio) = N3.frac (-15613024933) 1099511627776 := root129_rdn_cert (-15613024933 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G021082F03AtanDown = N3.frac (-15613024933) (1099511627776) := by simp only [q11EdgeS005G021082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-15613024933 : Int) * 1099511627776 = (-15613024933 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G021082F03AtanRatio) = q11EdgeS005G021082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G021082F03AtanUp_exact : rup q11EdgeS005G021082F03AtanRatio = q11EdgeS005G021082F03AtanUp := by
  have hBridge1 : q11EdgeS005G021082F03AtanRatio = N3.frac (-6004204439562289296661) (422832386756699157186644) := by simp only [q11EdgeS005G021082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (422832386756699157186644 : Nat) := by decide +kernel
  have hInt3 : ((-15613024932 : Int)-1) * 422832386756699157186644 < (-6004204439562289296661 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-6004204439562289296661 : Int) * 1099511627776 ≤ (-15613024932 : Int) * 422832386756699157186644 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G021082F03AtanRatio) = N3.frac (-15613024932) 1099511627776 := root129_rup_cert (-15613024932 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G021082F03AtanUp = N3.frac (-3903256233) (274877906944) := by simp only [q11EdgeS005G021082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-15613024932 : Int) * 274877906944 = (-3903256233 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G021082F03AtanRatio) = q11EdgeS005G021082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G021082F03AtanH0 : Rat := ((813354046581317585717830414631512467870142560738291097393331012648729880688853426843871292665499542651199049703752628884663 : Rat) / (315 * 2 ^ 400))
def q11EdgeS005G021082F03AtanH1 : Rat := ((224251508691962226839930192141045865899529374601340010824463293613715036154238714485586232491271793 : Rat) / (315 * 2 ^ 320))
def q11EdgeS005G021082F03AtanH2 : Rat := ((111295335660539306655362083726836804377613545729191152184103142687668754983 : Rat) / (315 * 2 ^ 240))
def q11EdgeS005G021082F03AtanH3 : Rat := ((13151452206591756795758373727309554102317328702029 : Rat) / (63 * 2 ^ 160))
def q11EdgeS005G021082F03AtanH4 : Rat := ((1208726374257535873170685 : Rat) / (9 * 2 ^ 80))
def q11EdgeS005G021082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G021082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G021082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G021082F03AtanP1 : Rat := ((243766547558479654489 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G021082F03AtanP2 : Rat := ((59422129708580523200972683444152817851121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G021082F03AtanP3 : Rat := ((14485127407632840880803090940419272306505362489996807521332169 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G021082F03AtanP4 : Rat := ((3530989499103368015157741301953413403658139133703764760937889460377069240120956641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G021082F03AtanP5 : Rat := ((860737119661673412588782401897977017421849083517717088737678113790937676064459747594470268433830011449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G021082F03AtanP6 : Rat := ((209818916015356105222982233083176842671468735962045517766952327024559383332498001399407658759285744277801664555996434244561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G021082F03AtanH6_exact : hsum (-q11EdgeS005G021082F03AtanDown ^ 2) 6 0 = q11EdgeS005G021082F03AtanH6 := by
  have hBridge1 : q11EdgeS005G021082F03AtanDown = N3.frac (-15613024933) (1099511627776) := by simp only [q11EdgeS005G021082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15613024933 : Int) * (-15613024933 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (243766547558479654489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082F03AtanDown * q11EdgeS005G021082F03AtanDown) = N3.frac (243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F03AtanDown ^ 2) = (q11EdgeS005G021082F03AtanDown * q11EdgeS005G021082F03AtanDown) := pow_two q11EdgeS005G021082F03AtanDown
  have hBridge8 : (q11EdgeS005G021082F03AtanDown ^ 2) = N3.frac (243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082F03AtanDown ^ 2)) = N3.frac (-243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G021082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G021082F03AtanH5_exact : hsum (-q11EdgeS005G021082F03AtanDown ^ 2) 5 1 = q11EdgeS005G021082F03AtanH5 := by
  have hBridge1 : q11EdgeS005G021082F03AtanDown = N3.frac (-15613024933) (1099511627776) := by simp only [q11EdgeS005G021082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15613024933 : Int) * (-15613024933 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (243766547558479654489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082F03AtanDown * q11EdgeS005G021082F03AtanDown) = N3.frac (243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F03AtanDown ^ 2) = (q11EdgeS005G021082F03AtanDown * q11EdgeS005G021082F03AtanDown) := pow_two q11EdgeS005G021082F03AtanDown
  have hBridge8 : (q11EdgeS005G021082F03AtanDown ^ 2) = N3.frac (243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082F03AtanDown ^ 2)) = N3.frac (-243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-243766547558479654489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G021082F03AtanDown ^ 2)) * q11EdgeS005G021082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G021082F03AtanDown ^ 2)) * q11EdgeS005G021082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G021082F03AtanDown ^ 2)) * q11EdgeS005G021082F03AtanH6)) = q11EdgeS005G021082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082F03AtanDown ^ 2) 5 0 q11EdgeS005G021082F03AtanH6 q11EdgeS005G021082F03AtanH5 q11EdgeS005G021082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_62806e13da13e798 : q11EdgeS005G021082F03AtanH4 = N3.frac (1208726374257535873170685) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G021082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F03AtanH4_exact : hsum (-q11EdgeS005G021082F03AtanDown ^ 2) 4 2 = q11EdgeS005G021082F03AtanH4 := by
  have hBridge1 : q11EdgeS005G021082F03AtanDown = N3.frac (-15613024933) (1099511627776) := by simp only [q11EdgeS005G021082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15613024933 : Int) * (-15613024933 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (243766547558479654489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082F03AtanDown * q11EdgeS005G021082F03AtanDown) = N3.frac (243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F03AtanDown ^ 2) = (q11EdgeS005G021082F03AtanDown * q11EdgeS005G021082F03AtanDown) := pow_two q11EdgeS005G021082F03AtanDown
  have hBridge8 : (q11EdgeS005G021082F03AtanDown ^ 2) = N3.frac (243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082F03AtanDown ^ 2)) = N3.frac (-243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082F03AtanH4 = N3.frac (1208726374257535873170685) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_62806e13da13e798
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-243766547558479654489 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-22160595232589059499 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G021082F03AtanDown ^ 2)) * q11EdgeS005G021082F03AtanH5) = N3.frac (-22160595232589059499) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-22160595232589059499 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208726374257535873170685 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G021082F03AtanDown ^ 2)) * q11EdgeS005G021082F03AtanH5)) = N3.frac (1208726374257535873170685) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208726374257535873170685 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208726374257535873170685 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G021082F03AtanDown ^ 2)) * q11EdgeS005G021082F03AtanH5)) = q11EdgeS005G021082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082F03AtanDown ^ 2) 4 1 q11EdgeS005G021082F03AtanH5 q11EdgeS005G021082F03AtanH4 q11EdgeS005G021082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6ed3e92f5e4069ac : q11EdgeS005G021082F03AtanH3 = N3.frac (13151452206591756795758373727309554102317328702029) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G021082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F03AtanH3_exact : hsum (-q11EdgeS005G021082F03AtanDown ^ 2) 3 3 = q11EdgeS005G021082F03AtanH3 := by
  have hBridge1 : q11EdgeS005G021082F03AtanDown = N3.frac (-15613024933) (1099511627776) := by simp only [q11EdgeS005G021082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15613024933 : Int) * (-15613024933 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (243766547558479654489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082F03AtanDown * q11EdgeS005G021082F03AtanDown) = N3.frac (243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F03AtanDown ^ 2) = (q11EdgeS005G021082F03AtanDown * q11EdgeS005G021082F03AtanDown) := pow_two q11EdgeS005G021082F03AtanDown
  have hBridge8 : (q11EdgeS005G021082F03AtanDown ^ 2) = N3.frac (243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082F03AtanDown ^ 2)) = N3.frac (-243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082F03AtanH3 = N3.frac (13151452206591756795758373727309554102317328702029) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6ed3e92f5e4069ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082F03AtanH4 = N3.frac (1208726374257535873170685) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_62806e13da13e798
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-243766547558479654489 : Int) * (1208726374257535873170685 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-294647055195638296398538162427582083723454965 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082F03AtanDown ^ 2)) * q11EdgeS005G021082F03AtanH4) = N3.frac (-294647055195638296398538162427582083723454965) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-294647055195638296398538162427582083723454965 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13151452206591756795758373727309554102317328702029 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G021082F03AtanDown ^ 2)) * q11EdgeS005G021082F03AtanH4)) = N3.frac (13151452206591756795758373727309554102317328702029) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13151452206591756795758373727309554102317328702029 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13151452206591756795758373727309554102317328702029 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G021082F03AtanDown ^ 2)) * q11EdgeS005G021082F03AtanH4)) = q11EdgeS005G021082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082F03AtanDown ^ 2) 3 2 q11EdgeS005G021082F03AtanH4 q11EdgeS005G021082F03AtanH3 q11EdgeS005G021082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ff1cbb26c1bd2cff : q11EdgeS005G021082F03AtanH2 = N3.frac (111295335660539306655362083726836804377613545729191152184103142687668754983) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G021082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F03AtanH2_exact : hsum (-q11EdgeS005G021082F03AtanDown ^ 2) 2 4 = q11EdgeS005G021082F03AtanH2 := by
  have hBridge1 : q11EdgeS005G021082F03AtanDown = N3.frac (-15613024933) (1099511627776) := by simp only [q11EdgeS005G021082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15613024933 : Int) * (-15613024933 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (243766547558479654489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082F03AtanDown * q11EdgeS005G021082F03AtanDown) = N3.frac (243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F03AtanDown ^ 2) = (q11EdgeS005G021082F03AtanDown * q11EdgeS005G021082F03AtanDown) := pow_two q11EdgeS005G021082F03AtanDown
  have hBridge8 : (q11EdgeS005G021082F03AtanDown ^ 2) = N3.frac (243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082F03AtanDown ^ 2)) = N3.frac (-243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082F03AtanH2 = N3.frac (111295335660539306655362083726836804377613545729191152184103142687668754983) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ff1cbb26c1bd2cff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082F03AtanH3 = N3.frac (13151452206591756795758373727309554102317328702029) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6ed3e92f5e4069ac
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-243766547558479654489 : Int) * (13151452206591756795758373727309554102317328702029 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-3205884099781221677131763993412423903587954794568435511609598753258181 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082F03AtanDown ^ 2)) * q11EdgeS005G021082F03AtanH3) = N3.frac (-3205884099781221677131763993412423903587954794568435511609598753258181) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-3205884099781221677131763993412423903587954794568435511609598753258181 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111295335660539306655362083726836804377613545729191152184103142687668754983 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G021082F03AtanDown ^ 2)) * q11EdgeS005G021082F03AtanH3)) = N3.frac (111295335660539306655362083726836804377613545729191152184103142687668754983) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111295335660539306655362083726836804377613545729191152184103142687668754983 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111295335660539306655362083726836804377613545729191152184103142687668754983 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G021082F03AtanDown ^ 2)) * q11EdgeS005G021082F03AtanH3)) = q11EdgeS005G021082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082F03AtanDown ^ 2) 2 3 q11EdgeS005G021082F03AtanH3 q11EdgeS005G021082F03AtanH2 q11EdgeS005G021082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f9a16a63620feba0 : q11EdgeS005G021082F03AtanH1 = N3.frac (224251508691962226839930192141045865899529374601340010824463293613715036154238714485586232491271793) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G021082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F03AtanH1_exact : hsum (-q11EdgeS005G021082F03AtanDown ^ 2) 1 5 = q11EdgeS005G021082F03AtanH1 := by
  have hBridge1 : q11EdgeS005G021082F03AtanDown = N3.frac (-15613024933) (1099511627776) := by simp only [q11EdgeS005G021082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15613024933 : Int) * (-15613024933 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (243766547558479654489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082F03AtanDown * q11EdgeS005G021082F03AtanDown) = N3.frac (243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F03AtanDown ^ 2) = (q11EdgeS005G021082F03AtanDown * q11EdgeS005G021082F03AtanDown) := pow_two q11EdgeS005G021082F03AtanDown
  have hBridge8 : (q11EdgeS005G021082F03AtanDown ^ 2) = N3.frac (243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082F03AtanDown ^ 2)) = N3.frac (-243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082F03AtanH1 = N3.frac (224251508691962226839930192141045865899529374601340010824463293613715036154238714485586232491271793) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f9a16a63620feba0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082F03AtanH2 = N3.frac (111295335660539306655362083726836804377613545729191152184103142687668754983) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ff1cbb26c1bd2cff
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-243766547558479654489 : Int) * (111295335660539306655362083726836804377613545729191152184103142687668754983 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-27130079733331811547087006757106133754600246108530019976075207618035052728543266824786637068687 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082F03AtanDown ^ 2)) * q11EdgeS005G021082F03AtanH2) = N3.frac (-27130079733331811547087006757106133754600246108530019976075207618035052728543266824786637068687) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-27130079733331811547087006757106133754600246108530019976075207618035052728543266824786637068687 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (224251508691962226839930192141045865899529374601340010824463293613715036154238714485586232491271793 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G021082F03AtanDown ^ 2)) * q11EdgeS005G021082F03AtanH2)) = N3.frac (224251508691962226839930192141045865899529374601340010824463293613715036154238714485586232491271793) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (224251508691962226839930192141045865899529374601340010824463293613715036154238714485586232491271793 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (224251508691962226839930192141045865899529374601340010824463293613715036154238714485586232491271793 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G021082F03AtanDown ^ 2)) * q11EdgeS005G021082F03AtanH2)) = q11EdgeS005G021082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082F03AtanDown ^ 2) 1 4 q11EdgeS005G021082F03AtanH2 q11EdgeS005G021082F03AtanH1 q11EdgeS005G021082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_76a5a489b654ef89 : q11EdgeS005G021082F03AtanH0 = N3.frac (813354046581317585717830414631512467870142560738291097393331012648729880688853426843871292665499542651199049703752628884663) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G021082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F03AtanH0_exact : hsum (-q11EdgeS005G021082F03AtanDown ^ 2) 0 6 = q11EdgeS005G021082F03AtanH0 := by
  have hBridge1 : q11EdgeS005G021082F03AtanDown = N3.frac (-15613024933) (1099511627776) := by simp only [q11EdgeS005G021082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15613024933 : Int) * (-15613024933 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (243766547558479654489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082F03AtanDown * q11EdgeS005G021082F03AtanDown) = N3.frac (243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F03AtanDown ^ 2) = (q11EdgeS005G021082F03AtanDown * q11EdgeS005G021082F03AtanDown) := pow_two q11EdgeS005G021082F03AtanDown
  have hBridge8 : (q11EdgeS005G021082F03AtanDown ^ 2) = N3.frac (243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082F03AtanDown ^ 2)) = N3.frac (-243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082F03AtanH0 = N3.frac (813354046581317585717830414631512467870142560738291097393331012648729880688853426843871292665499542651199049703752628884663) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_76a5a489b654ef89
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082F03AtanH1 = N3.frac (224251508691962226839930192141045865899529374601340010824463293613715036154238714485586232491271793) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f9a16a63620feba0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-243766547558479654489 : Int) * (224251508691962226839930192141045865899529374601340010824463293613715036154238714485586232491271793 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-54665016058620023784124549436272543714764002914309148326684661574120246451549464466993617743874251110449467662831528777 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082F03AtanDown ^ 2)) * q11EdgeS005G021082F03AtanH1) = N3.frac (-54665016058620023784124549436272543714764002914309148326684661574120246451549464466993617743874251110449467662831528777) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-54665016058620023784124549436272543714764002914309148326684661574120246451549464466993617743874251110449467662831528777 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (813354046581317585717830414631512467870142560738291097393331012648729880688853426843871292665499542651199049703752628884663 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G021082F03AtanDown ^ 2)) * q11EdgeS005G021082F03AtanH1)) = N3.frac (813354046581317585717830414631512467870142560738291097393331012648729880688853426843871292665499542651199049703752628884663) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (813354046581317585717830414631512467870142560738291097393331012648729880688853426843871292665499542651199049703752628884663 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (813354046581317585717830414631512467870142560738291097393331012648729880688853426843871292665499542651199049703752628884663 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G021082F03AtanDown ^ 2)) * q11EdgeS005G021082F03AtanH1)) = q11EdgeS005G021082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082F03AtanDown ^ 2) 0 5 q11EdgeS005G021082F03AtanH1 q11EdgeS005G021082F03AtanH0 q11EdgeS005G021082F03AtanH1_exact hBridge33
theorem q11EdgeS005G021082F03AtanP0_exact : (q11EdgeS005G021082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G021082F03AtanP0 := by
  have hBridge1 : q11EdgeS005G021082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G021082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a922b0858a1ad541 : q11EdgeS005G021082F03AtanP1 = N3.frac (243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G021082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F03AtanP1_exact : (q11EdgeS005G021082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G021082F03AtanP1 := by
  have hBridge1 : q11EdgeS005G021082F03AtanP1 = N3.frac (243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a922b0858a1ad541
  have hBridge2 : q11EdgeS005G021082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082F03AtanDown = N3.frac (-15613024933) (1099511627776) := by simp only [q11EdgeS005G021082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15613024933 : Int) * (-15613024933 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (243766547558479654489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082F03AtanDown * q11EdgeS005G021082F03AtanDown) = N3.frac (243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F03AtanDown ^ 2) = (q11EdgeS005G021082F03AtanDown * q11EdgeS005G021082F03AtanDown) := pow_two q11EdgeS005G021082F03AtanDown
  have hBridge10 : (q11EdgeS005G021082F03AtanDown ^ 2) = N3.frac (243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (243766547558479654489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (243766547558479654489 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082F03AtanP0 * (q11EdgeS005G021082F03AtanDown ^ 2)) = N3.frac (243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (243766547558479654489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (243766547558479654489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082F03AtanP0 * (q11EdgeS005G021082F03AtanDown ^ 2)) = q11EdgeS005G021082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F03AtanDown ^ 2) 0 q11EdgeS005G021082F03AtanP0 q11EdgeS005G021082F03AtanP1 q11EdgeS005G021082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ffb32386d777cdad : q11EdgeS005G021082F03AtanP2 = N3.frac (59422129708580523200972683444152817851121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G021082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F03AtanP2_exact : (q11EdgeS005G021082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G021082F03AtanP2 := by
  have hBridge1 : q11EdgeS005G021082F03AtanP2 = N3.frac (59422129708580523200972683444152817851121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ffb32386d777cdad
  have hBridge2 : q11EdgeS005G021082F03AtanP1 = N3.frac (243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a922b0858a1ad541
  have hBridge3 : q11EdgeS005G021082F03AtanDown = N3.frac (-15613024933) (1099511627776) := by simp only [q11EdgeS005G021082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15613024933 : Int) * (-15613024933 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (243766547558479654489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082F03AtanDown * q11EdgeS005G021082F03AtanDown) = N3.frac (243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F03AtanDown ^ 2) = (q11EdgeS005G021082F03AtanDown * q11EdgeS005G021082F03AtanDown) := pow_two q11EdgeS005G021082F03AtanDown
  have hBridge10 : (q11EdgeS005G021082F03AtanDown ^ 2) = N3.frac (243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (243766547558479654489 : Int) * (243766547558479654489 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (59422129708580523200972683444152817851121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082F03AtanP1 * (q11EdgeS005G021082F03AtanDown ^ 2)) = N3.frac (59422129708580523200972683444152817851121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59422129708580523200972683444152817851121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (59422129708580523200972683444152817851121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082F03AtanP1 * (q11EdgeS005G021082F03AtanDown ^ 2)) = q11EdgeS005G021082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F03AtanDown ^ 2) 1 q11EdgeS005G021082F03AtanP1 q11EdgeS005G021082F03AtanP2 q11EdgeS005G021082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_260aa163326c2bfe : q11EdgeS005G021082F03AtanP3 = N3.frac (14485127407632840880803090940419272306505362489996807521332169) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G021082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F03AtanP3_exact : (q11EdgeS005G021082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G021082F03AtanP3 := by
  have hBridge1 : q11EdgeS005G021082F03AtanP3 = N3.frac (14485127407632840880803090940419272306505362489996807521332169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_260aa163326c2bfe
  have hBridge2 : q11EdgeS005G021082F03AtanP2 = N3.frac (59422129708580523200972683444152817851121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ffb32386d777cdad
  have hBridge3 : q11EdgeS005G021082F03AtanDown = N3.frac (-15613024933) (1099511627776) := by simp only [q11EdgeS005G021082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15613024933 : Int) * (-15613024933 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (243766547558479654489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082F03AtanDown * q11EdgeS005G021082F03AtanDown) = N3.frac (243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F03AtanDown ^ 2) = (q11EdgeS005G021082F03AtanDown * q11EdgeS005G021082F03AtanDown) := pow_two q11EdgeS005G021082F03AtanDown
  have hBridge10 : (q11EdgeS005G021082F03AtanDown ^ 2) = N3.frac (243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59422129708580523200972683444152817851121 : Int) * (243766547558479654489 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (14485127407632840880803090940419272306505362489996807521332169 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082F03AtanP2 * (q11EdgeS005G021082F03AtanDown ^ 2)) = N3.frac (14485127407632840880803090940419272306505362489996807521332169) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14485127407632840880803090940419272306505362489996807521332169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (14485127407632840880803090940419272306505362489996807521332169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082F03AtanP2 * (q11EdgeS005G021082F03AtanDown ^ 2)) = q11EdgeS005G021082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F03AtanDown ^ 2) 2 q11EdgeS005G021082F03AtanP2 q11EdgeS005G021082F03AtanP3 q11EdgeS005G021082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_05682fb9a6da088b : q11EdgeS005G021082F03AtanP4 = N3.frac (3530989499103368015157741301953413403658139133703764760937889460377069240120956641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G021082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F03AtanP4_exact : (q11EdgeS005G021082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G021082F03AtanP4 := by
  have hBridge1 : q11EdgeS005G021082F03AtanP4 = N3.frac (3530989499103368015157741301953413403658139133703764760937889460377069240120956641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_05682fb9a6da088b
  have hBridge2 : q11EdgeS005G021082F03AtanP3 = N3.frac (14485127407632840880803090940419272306505362489996807521332169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_260aa163326c2bfe
  have hBridge3 : q11EdgeS005G021082F03AtanDown = N3.frac (-15613024933) (1099511627776) := by simp only [q11EdgeS005G021082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15613024933 : Int) * (-15613024933 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (243766547558479654489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082F03AtanDown * q11EdgeS005G021082F03AtanDown) = N3.frac (243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F03AtanDown ^ 2) = (q11EdgeS005G021082F03AtanDown * q11EdgeS005G021082F03AtanDown) := pow_two q11EdgeS005G021082F03AtanDown
  have hBridge10 : (q11EdgeS005G021082F03AtanDown ^ 2) = N3.frac (243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14485127407632840880803090940419272306505362489996807521332169 : Int) * (243766547558479654489 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3530989499103368015157741301953413403658139133703764760937889460377069240120956641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082F03AtanP3 * (q11EdgeS005G021082F03AtanDown ^ 2)) = N3.frac (3530989499103368015157741301953413403658139133703764760937889460377069240120956641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3530989499103368015157741301953413403658139133703764760937889460377069240120956641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3530989499103368015157741301953413403658139133703764760937889460377069240120956641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082F03AtanP3 * (q11EdgeS005G021082F03AtanDown ^ 2)) = q11EdgeS005G021082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F03AtanDown ^ 2) 3 q11EdgeS005G021082F03AtanP3 q11EdgeS005G021082F03AtanP4 q11EdgeS005G021082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8cdfecb80274fcdc : q11EdgeS005G021082F03AtanP5 = N3.frac (860737119661673412588782401897977017421849083517717088737678113790937676064459747594470268433830011449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G021082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F03AtanP5_exact : (q11EdgeS005G021082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G021082F03AtanP5 := by
  have hBridge1 : q11EdgeS005G021082F03AtanP5 = N3.frac (860737119661673412588782401897977017421849083517717088737678113790937676064459747594470268433830011449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8cdfecb80274fcdc
  have hBridge2 : q11EdgeS005G021082F03AtanP4 = N3.frac (3530989499103368015157741301953413403658139133703764760937889460377069240120956641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_05682fb9a6da088b
  have hBridge3 : q11EdgeS005G021082F03AtanDown = N3.frac (-15613024933) (1099511627776) := by simp only [q11EdgeS005G021082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15613024933 : Int) * (-15613024933 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (243766547558479654489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082F03AtanDown * q11EdgeS005G021082F03AtanDown) = N3.frac (243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F03AtanDown ^ 2) = (q11EdgeS005G021082F03AtanDown * q11EdgeS005G021082F03AtanDown) := pow_two q11EdgeS005G021082F03AtanDown
  have hBridge10 : (q11EdgeS005G021082F03AtanDown ^ 2) = N3.frac (243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3530989499103368015157741301953413403658139133703764760937889460377069240120956641 : Int) * (243766547558479654489 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (860737119661673412588782401897977017421849083517717088737678113790937676064459747594470268433830011449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082F03AtanP4 * (q11EdgeS005G021082F03AtanDown ^ 2)) = N3.frac (860737119661673412588782401897977017421849083517717088737678113790937676064459747594470268433830011449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (860737119661673412588782401897977017421849083517717088737678113790937676064459747594470268433830011449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (860737119661673412588782401897977017421849083517717088737678113790937676064459747594470268433830011449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082F03AtanP4 * (q11EdgeS005G021082F03AtanDown ^ 2)) = q11EdgeS005G021082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F03AtanDown ^ 2) 4 q11EdgeS005G021082F03AtanP4 q11EdgeS005G021082F03AtanP5 q11EdgeS005G021082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d251cf3422ab1dda : q11EdgeS005G021082F03AtanP6 = N3.frac (209818916015356105222982233083176842671468735962045517766952327024559383332498001399407658759285744277801664555996434244561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G021082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F03AtanP6_exact : (q11EdgeS005G021082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G021082F03AtanP6 := by
  have hBridge1 : q11EdgeS005G021082F03AtanP6 = N3.frac (209818916015356105222982233083176842671468735962045517766952327024559383332498001399407658759285744277801664555996434244561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d251cf3422ab1dda
  have hBridge2 : q11EdgeS005G021082F03AtanP5 = N3.frac (860737119661673412588782401897977017421849083517717088737678113790937676064459747594470268433830011449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8cdfecb80274fcdc
  have hBridge3 : q11EdgeS005G021082F03AtanDown = N3.frac (-15613024933) (1099511627776) := by simp only [q11EdgeS005G021082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15613024933 : Int) * (-15613024933 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (243766547558479654489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082F03AtanDown * q11EdgeS005G021082F03AtanDown) = N3.frac (243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F03AtanDown ^ 2) = (q11EdgeS005G021082F03AtanDown * q11EdgeS005G021082F03AtanDown) := pow_two q11EdgeS005G021082F03AtanDown
  have hBridge10 : (q11EdgeS005G021082F03AtanDown ^ 2) = N3.frac (243766547558479654489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (860737119661673412588782401897977017421849083517717088737678113790937676064459747594470268433830011449 : Int) * (243766547558479654489 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (209818916015356105222982233083176842671468735962045517766952327024559383332498001399407658759285744277801664555996434244561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082F03AtanP5 * (q11EdgeS005G021082F03AtanDown ^ 2)) = N3.frac (209818916015356105222982233083176842671468735962045517766952327024559383332498001399407658759285744277801664555996434244561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (209818916015356105222982233083176842671468735962045517766952327024559383332498001399407658759285744277801664555996434244561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (209818916015356105222982233083176842671468735962045517766952327024559383332498001399407658759285744277801664555996434244561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082F03AtanP5 * (q11EdgeS005G021082F03AtanDown ^ 2)) = q11EdgeS005G021082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F03AtanDown ^ 2) 5 q11EdgeS005G021082F03AtanP5 q11EdgeS005G021082F03AtanP6 q11EdgeS005G021082F03AtanP5_exact hBridge19
def q11EdgeS005G021082F03AtanSeries : QI := ⟨((-199576632487399030561754732802882481273452207411269437697768127662538618747384934179203284049208077384737102864102051190125485874121480302105472440204141777847 : Rat) / (4095 * 2 ^ 520)), ((-199576632474615470248208680793355528061083707667557189799325359748157918589160373826402232041141578973259339621181946780155796862300321586636199673549920676937 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS005G021082F03AtanShifted : QI := ⟨((309349384272600923048715446646116461437139594951296071488361757090921070284848620957001820085166720012713519334473664143717359068326062887512303233174865270990568869366562809 : Rat) / (390529632568359375 * 2 ^ 520)), ((309349384273820058365722263360189814250404382960553440827652481413093953872656742468286252624542015646498733279045041021750207179189679147004346471577523805738883788442730503 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS005G021082F03AtanPositive : QI := ⟨((1796229977404406935268183975536664590924998600124167155343964093738962151053225225950677924439084107215926432720759785742816085135331420435459632799205652934577927096297816057 : Rat) / (390529632568359375 * 2 ^ 520)), ((1796229977405626070591893059520405294217115394037679033947418392650408209797500386538139190926597974000835142179368451382615373731946215940343048370386011811602932175613231111 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS005G021082F03AtanValue : QI := ⟨((736681956587 : Rat) / 549755813888), ((184170489147 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_f63cdf7f1d48459b : q11EdgeS005G021082F03AtanSeries.lo = N3.frac (-199576632487399030561754732802882481273452207411269437697768127662538618747384934179203284049208077384737102864102051190125485874121480302105472440204141777847) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2d860055a12c67dc : q11EdgeS005G021082F03AtanSeries.hi = N3.frac (-199576632474615470248208680793355528061083707667557189799325359748157918589160373826402232041141578973259339621181946780155796862300321586636199673549920676937) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F03AtanSeries_exact : atser q11EdgeS005G021082F03AtanRatio = q11EdgeS005G021082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G021082F03AtanRatio q11EdgeS005G021082F03AtanDown q11EdgeS005G021082F03AtanUp q11EdgeS005G021082F03AtanH0 q11EdgeS005G021082F03AtanP6 q11EdgeS005G021082F03AtanSeries
    q11EdgeS005G021082F03AtanDown_exact q11EdgeS005G021082F03AtanUp_exact q11EdgeS005G021082F03AtanH0_exact q11EdgeS005G021082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082F03AtanDown = N3.frac (-15613024933) (1099511627776) := by simp only [q11EdgeS005G021082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G021082F03AtanUp = N3.frac (-3903256233) (274877906944) := by simp only [q11EdgeS005G021082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G021082F03AtanH0 = N3.frac (813354046581317585717830414631512467870142560738291097393331012648729880688853426843871292665499542651199049703752628884663) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_76a5a489b654ef89
  have hBridge7 : q11EdgeS005G021082F03AtanP6 = N3.frac (209818916015356105222982233083176842671468735962045517766952327024559383332498001399407658759285744277801664555996434244561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d251cf3422ab1dda
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-15613024933 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G021082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-15613024933 : Int) * (813354046581317585717830414631512467870142560738291097393331012648729880688853426843871292665499542651199049703752628884663 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (-12698917008630554877803850966307532168356897207071405791414008408406757997977183768495853990629384388313267685370596058440539400302579 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G021082F03AtanDown * q11EdgeS005G021082F03AtanH0) = N3.frac (-12698917008630554877803850966307532168356897207071405791414008408406757997977183768495853990629384388313267685370596058440539400302579) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G021082F03AtanDown) = N3.frac (15613024933) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-15613024933) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (15613024933 : Int) * (209818916015356105222982233083176842671468735962045517766952327024559383332498001399407658759285744277801664555996434244561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3275907967162787881720193129743657507477859702305410410576321165256815355309395925021620667639884170680779467141674702519425912639413 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G021082F03AtanDown) * q11EdgeS005G021082F03AtanP6) = N3.frac (3275907967162787881720193129743657507477859702305410410576321165256815355309395925021620667639884170680779467141674702519425912639413) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3275907967162787881720193129743657507477859702305410410576321165256815355309395925021620667639884170680779467141674702519425912639413 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3275907967162787881720193129743657507477859702305410410576321165256815355309395925021620667639884170680779467141674702519425912639413 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G021082F03AtanDown) * q11EdgeS005G021082F03AtanP6) / (13 : Rat)) = N3.frac (3275907967162787881720193129743657507477859702305410410576321165256815355309395925021620667639884170680779467141674702519425912639413) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-12698917008630554877803850966307532168356897207071405791414008408406757997977183768495853990629384388313267685370596058440539400302579 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3275907967162787881720193129743657507477859702305410410576321165256815355309395925021620667639884170680779467141674702519425912639413 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-199576632487399030561754732802882481273452207411269437697768127662538618747384934179203284049208077384737102864102051190125485874121480302105472440204141777847 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G021082F03AtanDown * q11EdgeS005G021082F03AtanH0) - (((-q11EdgeS005G021082F03AtanDown) * q11EdgeS005G021082F03AtanP6) / (13 : Rat))) = N3.frac (-199576632487399030561754732802882481273452207411269437697768127662538618747384934179203284049208077384737102864102051190125485874121480302105472440204141777847) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-12698917008630554877803850966307532168356897207071405791414008408406757997977183768495853990629384388313267685370596058440539400302579 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3275907967162787881720193129743657507477859702305410410576321165256815355309395925021620667639884170680779467141674702519425912639413 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-199576632487399030561752668980863168717086723689597699193538416610926166338826271096869172255534232465304339243081438063097956983057181047042885201879178947657 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G021082F03AtanDown * q11EdgeS005G021082F03AtanH0) + (((-q11EdgeS005G021082F03AtanDown) * q11EdgeS005G021082F03AtanP6) / (13 : Rat))) = N3.frac (-199576632487399030561752668980863168717086723689597699193538416610926166338826271096869172255534232465304339243081438063097956983057181047042885201879178947657) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-3903256233 : Int) * 1099511627776 - (-15613024933 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G021082F03AtanUp - q11EdgeS005G021082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-199576632487399030561752668980863168717086723689597699193538416610926166338826271096869172255534232465304339243081438063097956983057181047042885201879178947657 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-199576632474615470248208680793355528061083707667557189799325359748157918589160373826402232041141578973259339621181946780155796862300321586636199673549920676937 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G021082F03AtanDown * q11EdgeS005G021082F03AtanH0) + (((-q11EdgeS005G021082F03AtanDown) * q11EdgeS005G021082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G021082F03AtanUp - q11EdgeS005G021082F03AtanDown)) = N3.frac (-199576632474615470248208680793355528061083707667557189799325359748157918589160373826402232041141578973259339621181946780155796862300321586636199673549920676937) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G021082F03AtanSeries.lo = N3.frac (-199576632487399030561754732802882481273452207411269437697768127662538618747384934179203284049208077384737102864102051190125485874121480302105472440204141777847) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f63cdf7f1d48459b
  have hBridge53 : q11EdgeS005G021082F03AtanSeries.hi = N3.frac (-199576632474615470248208680793355528061083707667557189799325359748157918589160373826402232041141578973259339621181946780155796862300321586636199673549920676937) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d860055a12c67dc
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-199576632487399030561754732802882481273452207411269437697768127662538618747384934179203284049208077384737102864102051190125485874121480302105472440204141777847 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-199576632487399030561754732802882481273452207411269437697768127662538618747384934179203284049208077384737102864102051190125485874121480302105472440204141777847 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G021082F03AtanDown * q11EdgeS005G021082F03AtanH0) - (((-q11EdgeS005G021082F03AtanDown) * q11EdgeS005G021082F03AtanP6) / (13 : Rat))) = q11EdgeS005G021082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-199576632474615470248208680793355528061083707667557189799325359748157918589160373826402232041141578973259339621181946780155796862300321586636199673549920676937 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-199576632474615470248208680793355528061083707667557189799325359748157918589160373826402232041141578973259339621181946780155796862300321586636199673549920676937 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G021082F03AtanDown * q11EdgeS005G021082F03AtanH0) + (((-q11EdgeS005G021082F03AtanDown) * q11EdgeS005G021082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G021082F03AtanUp - q11EdgeS005G021082F03AtanDown)) = q11EdgeS005G021082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_46f7cef8616916e3 : q11EdgeS005G021082F03AtanShifted.lo = N3.frac (309349384272600923048715446646116461437139594951296071488361757090921070284848620957001820085166720012713519334473664143717359068326062887512303233174865270990568869366562809) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a9d79e3fd86a88e1 : q11EdgeS005G021082F03AtanShifted.hi = N3.frac (309349384273820058365722263360189814250404382960553440827652481413093953872656742468286252624542015646498733279045041021750207179189679147004346471577523805738883788442730503) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F03AtanShifted_exact : atanS q11EdgeS005G021082F03AtanReduced = q11EdgeS005G021082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G021082F03AtanReduced q11EdgeS005G021082F03AtanRatio q11EdgeS005G021082F03AtanIndex q11EdgeS005G021082F03AtanSeries q11EdgeS005G021082F03AtanShifted
    q11EdgeS005G021082F03AtanIndex_exact q11EdgeS005G021082F03AtanRatio_exact q11EdgeS005G021082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G021082F03AtanSeries.lo = N3.frac (-199576632487399030561754732802882481273452207411269437697768127662538618747384934179203284049208077384737102864102051190125485874121480302105472440204141777847) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f63cdf7f1d48459b
  have hBridge9 : q11EdgeS005G021082F03AtanSeries.hi = N3.frac (-199576632474615470248208680793355528061083707667557189799325359748157918589160373826402232041141578973259339621181946780155796862300321586636199673549920676937) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d860055a12c67dc
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-199576632487399030561754732802882481273452207411269437697768127662538618747384934179203284049208077384737102864102051190125485874121480302105472440204141777847 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (309349384272600923048715446646116461437139594951296071488361757090921070284848620957001820085166720012713519334473664143717359068326062887512303233174865270990568869366562809 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G021082F03AtanSeries.lo) = N3.frac (309349384272600923048715446646116461437139594951296071488361757090921070284848620957001820085166720012713519334473664143717359068326062887512303233174865270990568869366562809) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-199576632474615470248208680793355528061083707667557189799325359748157918589160373826402232041141578973259339621181946780155796862300321586636199673549920676937 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (309349384273820058365722263360189814250404382960553440827652481413093953872656742468286252624542015646498733279045041021750207179189679147004346471577523805738883788442730503 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G021082F03AtanSeries.hi) = N3.frac (309349384273820058365722263360189814250404382960553440827652481413093953872656742468286252624542015646498733279045041021750207179189679147004346471577523805738883788442730503) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G021082F03AtanShifted.lo = N3.frac (309349384272600923048715446646116461437139594951296071488361757090921070284848620957001820085166720012713519334473664143717359068326062887512303233174865270990568869366562809) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46f7cef8616916e3
  have hBridge21 : q11EdgeS005G021082F03AtanShifted.hi = N3.frac (309349384273820058365722263360189814250404382960553440827652481413093953872656742468286252624542015646498733279045041021750207179189679147004346471577523805738883788442730503) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9d79e3fd86a88e1
  have hInt22 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (309349384272600923048715446646116461437139594951296071488361757090921070284848620957001820085166720012713519334473664143717359068326062887512303233174865270990568869366562809 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (309349384272600923048715446646116461437139594951296071488361757090921070284848620957001820085166720012713519334473664143717359068326062887512303233174865270990568869366562809 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G021082F03AtanSeries.lo) = q11EdgeS005G021082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (309349384273820058365722263360189814250404382960553440827652481413093953872656742468286252624542015646498733279045041021750207179189679147004346471577523805738883788442730503 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (309349384273820058365722263360189814250404382960553440827652481413093953872656742468286252624542015646498733279045041021750207179189679147004346471577523805738883788442730503 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G021082F03AtanSeries.hi) = q11EdgeS005G021082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G021082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_336f6f6446954b4b : q11EdgeS005G021082F03AtanPositive.lo = N3.frac (1796229977404406935268183975536664590924998600124167155343964093738962151053225225950677924439084107215926432720759785742816085135331420435459632799205652934577927096297816057) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_96d9f1b1d374d735 : q11EdgeS005G021082F03AtanPositive.hi = N3.frac (1796229977405626070591893059520405294217115394037679033947418392650408209797500386538139190926597974000835142179368451382615373731946215940343048370386011811602932175613231111) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F03AtanPositive_exact : atanP q11EdgeS005G021082F03AtanMagnitude = q11EdgeS005G021082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G021082F03AtanMagnitude q11EdgeS005G021082F03AtanReduced q11EdgeS005G021082F03AtanShifted q11EdgeS005G021082F03AtanPositive
    q11EdgeS005G021082F03AtanReduced_exact q11EdgeS005G021082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082F03AtanMagnitude = N3.frac (99843161850962289296661) (23459739352850000000000) := by simp only [q11EdgeS005G021082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 23459739352850000000000 < (99843161850962289296661 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G021082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G021082F03AtanShifted.lo = N3.frac (309349384272600923048715446646116461437139594951296071488361757090921070284848620957001820085166720012713519334473664143717359068326062887512303233174865270990568869366562809) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46f7cef8616916e3
  have hBridge24 : q11EdgeS005G021082F03AtanShifted.hi = N3.frac (309349384273820058365722263360189814250404382960553440827652481413093953872656742468286252624542015646498733279045041021750207179189679147004346471577523805738883788442730503) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9d79e3fd86a88e1
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (309349384273820058365722263360189814250404382960553440827652481413093953872656742468286252624542015646498733279045041021750207179189679147004346471577523805738883788442730503 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1796229977404406935268183975536664590924998600124167155343964093738962151053225225950677924439084107215926432720759785742816085135331420435459632799205652934577927096297816057 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G021082F03AtanShifted.hi) = N3.frac (1796229977404406935268183975536664590924998600124167155343964093738962151053225225950677924439084107215926432720759785742816085135331420435459632799205652934577927096297816057) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (309349384272600923048715446646116461437139594951296071488361757090921070284848620957001820085166720012713519334473664143717359068326062887512303233174865270990568869366562809 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1796229977405626070591893059520405294217115394037679033947418392650408209797500386538139190926597974000835142179368451382615373731946215940343048370386011811602932175613231111 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G021082F03AtanShifted.lo) = N3.frac (1796229977405626070591893059520405294217115394037679033947418392650408209797500386538139190926597974000835142179368451382615373731946215940343048370386011811602932175613231111) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G021082F03AtanPositive.lo = N3.frac (1796229977404406935268183975536664590924998600124167155343964093738962151053225225950677924439084107215926432720759785742816085135331420435459632799205652934577927096297816057) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_336f6f6446954b4b
  have hBridge46 : q11EdgeS005G021082F03AtanPositive.hi = N3.frac (1796229977405626070591893059520405294217115394037679033947418392650408209797500386538139190926597974000835142179368451382615373731946215940343048370386011811602932175613231111) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96d9f1b1d374d735
  have hInt47 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (1796229977404406935268183975536664590924998600124167155343964093738962151053225225950677924439084107215926432720759785742816085135331420435459632799205652934577927096297816057 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1796229977404406935268183975536664590924998600124167155343964093738962151053225225950677924439084107215926432720759785742816085135331420435459632799205652934577927096297816057 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G021082F03AtanShifted.hi) = q11EdgeS005G021082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (1796229977405626070591893059520405294217115394037679033947418392650408209797500386538139190926597974000835142179368451382615373731946215940343048370386011811602932175613231111 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1796229977405626070591893059520405294217115394037679033947418392650408209797500386538139190926597974000835142179368451382615373731946215940343048370386011811602932175613231111 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G021082F03AtanShifted.lo) = q11EdgeS005G021082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G021082F03AtanValue_exact : atanI q11EdgeS005G021082F03AtanArgument = q11EdgeS005G021082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G021082F03AtanArgument q11EdgeS005G021082F03AtanMagnitude q11EdgeS005G021082F03AtanPositive q11EdgeS005G021082F03AtanValue
    q11EdgeS005G021082F03AtanMagnitude_exact q11EdgeS005G021082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082F03AtanArgument = N3.frac (99843161850962289296661) (23459739352850000000000) := by simp only [q11EdgeS005G021082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 23459739352850000000000 ≤ (99843161850962289296661 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G021082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082F03AtanPositive.lo = N3.frac (1796229977404406935268183975536664590924998600124167155343964093738962151053225225950677924439084107215926432720759785742816085135331420435459632799205652934577927096297816057) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_336f6f6446954b4b
  have hBridge10 : q11EdgeS005G021082F03AtanPositive.hi = N3.frac (1796229977405626070591893059520405294217115394037679033947418392650408209797500386538139190926597974000835142179368451382615373731946215940343048370386011811602932175613231111) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96d9f1b1d374d735
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1473363913174 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) ≤ (1796229977404406935268183975536664590924998600124167155343964093738962151053225225950677924439084107215926432720759785742816085135331420435459632799205652934577927096297816057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 945525875437595983401818601070460176373314088518132678408935730295388114907466371643615001631821409599772114579761993466143063921771062826127940648943729170268836105899999232 rfl
  have hInt13 : (1796229977404406935268183975536664590924998600124167155343964093738962151053225225950677924439084107215926432720759785742816085135331420435459632799205652934577927096297816057 : Int) * 1099511627776 < ((1473363913174 : Int)+1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 394927578495874112368582579780441676459400829336502352884472084939978674720247858581084101175636342753515982570473855612131402633769005629210091398905742829731163894100000767 rfl
  have hBridge14 : (rdn q11EdgeS005G021082F03AtanPositive.lo) = N3.frac (1473363913174) 1099511627776 := root129_rdn_cert (1473363913174 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1473363913176 : Int)-1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) < (1796229977405626070591893059520405294217115394037679033947418392650408209797500386538139190926597974000835142179368451382615373731946215940343048370386011811602932175613231111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 945525885754721504472048814441936428092374174659239459664448842997721664043089672455805546871358465640745671224562439178597046185963006145971091158709000183028829858494939135 rfl
  have hInt17 : (1796229977405626070591893059520405294217115394037679033947418392650408209797500386538139190926597974000835142179368451382615373731946215940343048370386011811602932175613231111 : Int) * 1099511627776 ≤ (1473363913176 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 394927568178748591298352366408965424740340743195395571628958972237645125584624557768893555936099286712542425925673409899677420369577062309366940889140471816971170141505060864 rfl
  have hBridge18 : (rup q11EdgeS005G021082F03AtanPositive.hi) = N3.frac (1473363913176) 1099511627776 := root129_rup_cert (1473363913176 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G021082F03AtanValue.lo = N3.frac (736681956587) (549755813888) := by simp only [q11EdgeS005G021082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G021082F03AtanValue.hi = N3.frac (184170489147) (137438953472) := by simp only [q11EdgeS005G021082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1473363913174 : Int) * 549755813888 = (736681956587 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G021082F03AtanPositive.lo) = q11EdgeS005G021082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1473363913176 : Int) * 137438953472 = (184170489147 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G021082F03AtanPositive.hi) = q11EdgeS005G021082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G021082F03 : EV := ⟨⟨((2904504431613 : Rat) / 1099511627776), ((2904504431619 : Rat) / 1099511627776)⟩, ⟨((3018755873335 : Rat) / 2199023255552), ((3018755873337 : Rat) / 2199023255552)⟩, ⟨((736681956587 : Rat) / 549755813888), ((184170489147 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G021082F03AtU_exact : edge q11EdgeS005G021082F03U q11EdgeS005G021082Y = q11EdgeS005G021082F03 := by
  refine q11Edge082_exact q11EdgeS005G021082F03U q11EdgeS005G021082Y q11EdgeS005G021082F03LogArgument q11EdgeS005G021082F03AtanArgument q11EdgeS005G021082F03LogValue q11EdgeS005G021082F03AtanValue q11EdgeS005G021082F03
    q11EdgeS005G021082F03LogArgument_exact q11EdgeS005G021082F03AtanArgument_exact q11EdgeS005G021082F03LogValue_exact q11EdgeS005G021082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082F03U = N3.frac (99843161850962289296661) (25989659636683470445000) := by simp only [q11EdgeS005G021082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 25989659636683470445000 ≤ (99843161850962289296661 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G021082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (5197931927336694089 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 5197931927336694089 ≤ (4691947870570000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G021082F03LogValue.lo = N3.frac (3018755873335) (1099511627776) := by simp only [q11EdgeS005G021082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G021082F03LogValue.hi = N3.frac (3018755873337) (1099511627776) := by simp only [q11EdgeS005G021082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (3018755873335 : Int) * (2199023255552 : Int) = (3018755873335 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F03LogValue.lo) = N3.frac (3018755873335) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (3018755873337 : Int) * (2199023255552 : Int) = (3018755873337 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F03LogValue.hi) = N3.frac (3018755873337) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G021082F03AtanValue.lo = N3.frac (736681956587) (549755813888) := by simp only [q11EdgeS005G021082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G021082F03AtanValue.hi = N3.frac (184170489147) (137438953472) := by simp only [q11EdgeS005G021082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((3018755873335 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (819732617783 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F03LogValue.lo) - (1 : Rat)) = N3.frac (819732617783) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (57151865944948094702109474160640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (99843161850962289296661 : Int) * (819732617783 : Int) * (57151865944948094702109474160640000 : Int) = (81844696431821077102766483411122563 : Int) * 25989659636683470445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F03LogValue.lo) - (1 : Rat))) = N3.frac (81844696431821077102766483411122563) (57151865944948094702109474160640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (22324947634745349493011513344 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (4691947870570000000 : Int) * (736681956587 : Int) * (22324947634745349493011513344 : Int) = (27003697949185279960504609375 : Int) * 5197931927336694089 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G021082Y * q11EdgeS005G021082F03AtanValue.lo) = N3.frac (27003697949185279960504609375) (22324947634745349493011513344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (57151865944948094702109474160640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (22324947634745349493011513344 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (57151865944948094702109474160640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((81844696431821077102766483411122563 : Int) * 22324947634745349493011513344 + (27003697949185279960504609375 : Int) * 57151865944948094702109474160640000) * (57151865944948094702109474160640000 : Int) = (150974163181735393801658283411122563 : Int) * 57151865944948094702109474160640000 * 22324947634745349493011513344 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082F03AtanValue.lo)) = N3.frac (150974163181735393801658283411122563) (57151865944948094702109474160640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((3018755873337 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (819732617785 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F03LogValue.hi) - (1 : Rat)) = N3.frac (819732617785) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (11430373188989618940421894832128000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (99843161850962289296661 : Int) * (819732617785 : Int) * (11430373188989618940421894832128000 : Int) = (16368939286404152685293681597943177 : Int) * 25989659636683470445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F03LogValue.hi) - (1 : Rat))) = N3.frac (16368939286404152685293681597943177) (11430373188989618940421894832128000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (5581236908686337373252878336 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (4691947870570000000 : Int) * (184170489147 : Int) * (5581236908686337373252878336 : Int) = (6750924487305483950810859375 : Int) * 5197931927336694089 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G021082Y * q11EdgeS005G021082F03AtanValue.hi) = N3.frac (6750924487305483950810859375) (5581236908686337373252878336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11430373188989618940421894832128000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5581236908686337373252878336 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (11430373188989618940421894832128000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((16368939286404152685293681597943177 : Int) * 5581236908686337373252878336 + (6750924487305483950810859375 : Int) * 11430373188989618940421894832128000) * (11430373188989618940421894832128000 : Int) = (30194832636405783816554321597943177 : Int) * 11430373188989618940421894832128000 * 5581236908686337373252878336 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082F03AtanValue.hi)) = N3.frac (30194832636405783816554321597943177) (11430373188989618940421894832128000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (57151865944948094702109474160640000 : Nat) := by decide +kernel
  have hInt79 : (2904504431613 : Int) * 57151865944948094702109474160640000 ≤ (150974163181735393801658283411122563 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (150974163181735393801658283411122563 : Int) * 1099511627776 < ((2904504431613 : Int)+1) * 57151865944948094702109474160640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082F03AtanValue.lo))) = N3.frac (2904504431613) 1099511627776 := root129_rdn_cert (2904504431613 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11430373188989618940421894832128000 : Nat) := by decide +kernel
  have hInt83 : ((2904504431619 : Int)-1) * 11430373188989618940421894832128000 < (30194832636405783816554321597943177 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (30194832636405783816554321597943177 : Int) * 1099511627776 ≤ (2904504431619 : Int) * 11430373188989618940421894832128000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082F03AtanValue.hi))) = N3.frac (2904504431619) 1099511627776 := root129_rup_cert (2904504431619 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G021082F03.g.lo = N3.frac (2904504431613) (1099511627776) := by simp only [q11EdgeS005G021082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2904504431613 : Int) * 1099511627776 = (2904504431613 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082F03AtanValue.lo))) = q11EdgeS005G021082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G021082F03.g.hi = N3.frac (2904504431619) (1099511627776) := by simp only [q11EdgeS005G021082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2904504431619 : Int) * 1099511627776 = (2904504431619 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082F03AtanValue.hi))) = q11EdgeS005G021082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G021082F03.l.lo = N3.frac (3018755873335) (2199023255552) := by simp only [q11EdgeS005G021082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3018755873335 : Int) * 2199023255552 = (3018755873335 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F03LogValue.lo) = q11EdgeS005G021082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G021082F03.l.hi = N3.frac (3018755873337) (2199023255552) := by simp only [q11EdgeS005G021082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (3018755873337 : Int) * 2199023255552 = (3018755873337 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F03LogValue.hi) = q11EdgeS005G021082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G021082F03.a.lo = N3.frac (736681956587) (549755813888) := by simp only [q11EdgeS005G021082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (736681956587 : Int) * 549755813888 = (736681956587 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G021082F03AtanValue.lo = q11EdgeS005G021082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G021082F03.a.hi = N3.frac (184170489147) (137438953472) := by simp only [q11EdgeS005G021082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (184170489147 : Int) * 137438953472 = (184170489147 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G021082F03AtanValue.hi = q11EdgeS005G021082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G021082F03_exact : edge (q11EdgeS005G021082X + frequencyEdge 3) q11EdgeS005G021082Y = q11EdgeS005G021082F03 := by
  rw [q11EdgeS005G021082F03U_exact]
  exact q11EdgeS005G021082F03AtU_exact

end Li2Lean.P0.Q11Data
end
