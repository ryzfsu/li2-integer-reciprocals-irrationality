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

def q11EdgeS005G021082F00U : Rat := ((21874182940911877961661 : Rat) / 25989659636683470445000)
def q11EdgeS005G021082F00LogArgument : Rat := ((1028839249836139151108608061943643020185878921 : Rat) / 675462408030653980970098047889188498025000000)
def q11EdgeS005G021082F00AtanArgument : Rat := ((21874182940911877961661 : Rat) / 23459739352850000000000)
theorem q11EdgeS005G021082F00U_exact : q11EdgeS005G021082X + frequencyEdge 0 = q11EdgeS005G021082F00U := by
  have hBridge1 : q11EdgeS005G021082X = N3.frac (8879353122570142739161) (25989659636683470445000) := by simp only [q11EdgeS005G021082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((8879353122570142739161 : Int) * 2 + (1 : Int) * 25989659636683470445000) * (25989659636683470445000 : Int) = (21874182940911877961661 : Int) * 25989659636683470445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G021082X + frequencyEdge 0) = N3.frac (21874182940911877961661) (25989659636683470445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G021082F00U = N3.frac (21874182940911877961661) (25989659636683470445000) := by simp only [q11EdgeS005G021082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (21874182940911877961661 : Int) * 25989659636683470445000 = (21874182940911877961661 : Int) * 25989659636683470445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G021082X + frequencyEdge 0) = q11EdgeS005G021082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G021082F00LogArgument_exact : q11EdgeS005G021082F00U ^ 2 + q11EdgeS005G021082Y ^ 2 = q11EdgeS005G021082F00LogArgument := by
  have hBridge1 : q11EdgeS005G021082F00U = N3.frac (21874182940911877961661) (25989659636683470445000) := by simp only [q11EdgeS005G021082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (21874182940911877961661 : Int) * (21874182940911877961661 : Int) * (675462408030653980970098047889188498025000000 : Int) = (478479879332480214305485561943643020185878921 : Int) * 25989659636683470445000 * 25989659636683470445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082F00U * q11EdgeS005G021082F00U) = N3.frac (478479879332480214305485561943643020185878921) (675462408030653980970098047889188498025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F00U ^ 2) = (q11EdgeS005G021082F00U * q11EdgeS005G021082F00U) := pow_two q11EdgeS005G021082F00U
  have hBridge8 : (q11EdgeS005G021082F00U ^ 2) = N3.frac (478479879332480214305485561943643020185878921) (675462408030653980970098047889188498025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((478479879332480214305485561943643020185878921 : Int) * 27018496321226159238803921915567539921 + (22014374820146357472124900000000000000 : Int) * 675462408030653980970098047889188498025000000) * (675462408030653980970098047889188498025000000 : Int) = (1028839249836139151108608061943643020185878921 : Int) * 675462408030653980970098047889188498025000000 * 27018496321226159238803921915567539921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G021082F00U ^ 2) + (q11EdgeS005G021082Y ^ 2)) = N3.frac (1028839249836139151108608061943643020185878921) (675462408030653980970098047889188498025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G021082F00LogArgument = N3.frac (1028839249836139151108608061943643020185878921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1028839249836139151108608061943643020185878921 : Int) * 675462408030653980970098047889188498025000000 = (1028839249836139151108608061943643020185878921 : Int) * 675462408030653980970098047889188498025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G021082F00U ^ 2) + (q11EdgeS005G021082Y ^ 2)) = q11EdgeS005G021082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G021082F00AtanArgument_exact : q11EdgeS005G021082F00U / q11EdgeS005G021082Y = q11EdgeS005G021082F00AtanArgument := by
  have hBridge1 : q11EdgeS005G021082F00U = N3.frac (21874182940911877961661) (25989659636683470445000) := by simp only [q11EdgeS005G021082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082Y = N3.frac (4691947870570000000) (5197931927336694089) := by simp only [q11EdgeS005G021082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4691947870570000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (21874182940911877961661 : Int) * 5197931927336694089 * (23459739352850000000000 : Int) = (21874182940911877961661 : Int) * 25989659636683470445000 * (4691947870570000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082F00U / q11EdgeS005G021082Y) = N3.frac (21874182940911877961661) (23459739352850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G021082F00AtanArgument = N3.frac (21874182940911877961661) (23459739352850000000000) := by simp only [q11EdgeS005G021082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (21874182940911877961661 : Int) * 23459739352850000000000 = (21874182940911877961661 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G021082F00U / q11EdgeS005G021082Y) = q11EdgeS005G021082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G021082F00LogK : Int := 1
def q11EdgeS005G021082F00LogDown : Rat := ((418683817507 : Rat) / 549755813888)
def q11EdgeS005G021082F00LogUp : Rat := ((837367635015 : Rat) / 1099511627776)
def q11EdgeS005G021082F00LogY : Rat := ((-131071996381 : Rat) / 968439631395)
theorem q11EdgeS005G021082F00LogK_exact : logRed q11EdgeS005G021082F00LogArgument = q11EdgeS005G021082F00LogK := by
  have hBridge1 : q11EdgeS005G021082F00LogArgument = N3.frac (1028839249836139151108608061943643020185878921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (675462408030653980970098047889188498025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (84342247703702007127965355262893468067959481 : Int) * 1028839249836139151108608061943643020185878921 + (-128466978806365458915779589703183234157228920 : Int) * 675462408030653980970098047889188498025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G021082F00LogArgument.num = (1028839249836139151108608061943643020185878921 : Int) ∧ q11EdgeS005G021082F00LogArgument.den = (675462408030653980970098047889188498025000000 : Nat) := N3.canonical hInt2 (84342247703702007127965355262893468067959481) (-128466978806365458915779589703183234157228920) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1028839249836139151108608061943643020185878921 := by decide +kernel
  have hInt6 : (1028839249836139151108608061943643020185878921 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1028839249836139151108608061943643020185878921 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 148 ≤ 675462408030653980970098047889188498025000000 := by decide +kernel
  have hInt9 : (675462408030653980970098047889188498025000000 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 675462408030653980970098047889188498025000000 = 148 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1350924816061307961940196095778376996050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1028839249836139151108608061943643020185878921 : Int) * 1 * (1350924816061307961940196095778376996050000000 : Int) = (1028839249836139151108608061943643020185878921 : Int) * 675462408030653980970098047889188498025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082F00LogArgument / pow2z (1 : Int)) = N3.frac (1028839249836139151108608061943643020185878921) (1350924816061307961940196095778376996050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1350924816061307961940196095778376996050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1028839249836139151108608061943643020185878921 : Int) * 3 ≤ (4 : Int) * 1350924816061307961940196095778376996050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G021082F00LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1350924816061307961940196095778376996050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1350924816061307961940196095778376996050000000 ≤ (1028839249836139151108608061943643020185878921 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G021082F00LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 148 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G021082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G021082F00LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1028839249836139151108608061943643020185878921 : Int) - (Nat.log2 675462408030653980970098047889188498025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G021082F00LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G021082F00LogDown_exact : rdn (q11EdgeS005G021082F00LogArgument / pow2z q11EdgeS005G021082F00LogK) = q11EdgeS005G021082F00LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G021082F00LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G021082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G021082F00LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F00LogArgument = N3.frac (1028839249836139151108608061943643020185878921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1350924816061307961940196095778376996050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1028839249836139151108608061943643020185878921 : Int) * 1 * (1350924816061307961940196095778376996050000000 : Int) = (1028839249836139151108608061943643020185878921 : Int) * 675462408030653980970098047889188498025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082F00LogArgument / pow2z q11EdgeS005G021082F00LogK) = N3.frac (1028839249836139151108608061943643020185878921) (1350924816061307961940196095778376996050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1350924816061307961940196095778376996050000000 : Nat) := by decide +kernel
  have hInt17 : (837367635014 : Int) * 1350924816061307961940196095778376996050000000 ≤ (1028839249836139151108608061943643020185878921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1028839249836139151108608061943643020185878921 : Int) * 1099511627776 < ((837367635014 : Int)+1) * 1350924816061307961940196095778376996050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G021082F00LogArgument / pow2z q11EdgeS005G021082F00LogK)) = N3.frac (837367635014) 1099511627776 := root129_rdn_cert (837367635014 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G021082F00LogDown = N3.frac (418683817507) (549755813888) := by simp only [q11EdgeS005G021082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (837367635014 : Int) * 549755813888 = (418683817507 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G021082F00LogArgument / pow2z q11EdgeS005G021082F00LogK)) = q11EdgeS005G021082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G021082F00LogUp_exact : rup (q11EdgeS005G021082F00LogArgument / pow2z q11EdgeS005G021082F00LogK) = q11EdgeS005G021082F00LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G021082F00LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G021082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G021082F00LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F00LogArgument = N3.frac (1028839249836139151108608061943643020185878921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1350924816061307961940196095778376996050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1028839249836139151108608061943643020185878921 : Int) * 1 * (1350924816061307961940196095778376996050000000 : Int) = (1028839249836139151108608061943643020185878921 : Int) * 675462408030653980970098047889188498025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082F00LogArgument / pow2z q11EdgeS005G021082F00LogK) = N3.frac (1028839249836139151108608061943643020185878921) (1350924816061307961940196095778376996050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1350924816061307961940196095778376996050000000 : Nat) := by decide +kernel
  have hInt17 : ((837367635015 : Int)-1) * 1350924816061307961940196095778376996050000000 < (1028839249836139151108608061943643020185878921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1028839249836139151108608061943643020185878921 : Int) * 1099511627776 ≤ (837367635015 : Int) * 1350924816061307961940196095778376996050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G021082F00LogArgument / pow2z q11EdgeS005G021082F00LogK)) = N3.frac (837367635015) 1099511627776 := root129_rup_cert (837367635015 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G021082F00LogUp = N3.frac (837367635015) (1099511627776) := by simp only [q11EdgeS005G021082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (837367635015 : Int) * 1099511627776 = (837367635015 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G021082F00LogArgument / pow2z q11EdgeS005G021082F00LogK)) = q11EdgeS005G021082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G021082F00LogY_exact : logCoordinate q11EdgeS005G021082F00LogDown = q11EdgeS005G021082F00LogY := by
  have hBridge1 : q11EdgeS005G021082F00LogDown = N3.frac (418683817507) (549755813888) := by simp only [q11EdgeS005G021082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((418683817507 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-131071996381 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G021082F00LogDown - (1 : Rat)) = N3.frac (-131071996381) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((418683817507 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (968439631395 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G021082F00LogDown + (1 : Rat)) = N3.frac (968439631395) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (968439631395 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (968439631395 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-131071996381 : Int) * 549755813888 * (968439631395 : Int) = (-131071996381 : Int) * 549755813888 * (968439631395 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G021082F00LogDown - (1 : Rat)) / (q11EdgeS005G021082F00LogDown + (1 : Rat))) = N3.frac (-131071996381) (968439631395) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G021082F00LogDown = ((q11EdgeS005G021082F00LogDown - (1 : Rat)) / (q11EdgeS005G021082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G021082F00LogDown = N3.frac (-131071996381) (968439631395) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G021082F00LogY = N3.frac (-131071996381) (968439631395) := by simp only [q11EdgeS005G021082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (968439631395 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (968439631395 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-131071996381 : Int) * 968439631395 = (-131071996381 : Int) * 968439631395 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G021082F00LogDown = q11EdgeS005G021082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G021082F00LogH0 : Rat := ((6246644971234462175915334080508932648569340901870297591261765371993547931109148899325632772982646949286362834499657995548 : Rat) / 6208315127368867356987357766347454793112793992903358674539340507169596039682834217354822182383665445200604690039580078125)
def q11EdgeS005G021082F00LogH1 : Rat := ((2231090677798992725588688735455425065718887384345300261412184618354569053877772339831844132119543 : Rat) / 6619552724388560668559354642705477271400709122850646959240173278708186455296034069221318489453125)
def q11EdgeS005G021082F00LogH2 : Rat := ((1430342926164793058515248912992315373233896529976447319383753575648485088 : Rat) / 7058030620544648577020840489608369387655311418329407503472165789115828125)
def q11EdgeS005G021082F00LogH3 : Rat := ((1090625480896489476614362383496032800314841699183 : Rat) / 7525553207999758970123175465010819324498607683125)
def q11EdgeS005G021082F00LogH4 : Rat := ((129274658399247235308404 : Rat) / 1146292057357924240678475)
def q11EdgeS005G021082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G021082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G021082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G021082F00LogP1 : Rat := ((17179868235300877097161 : Rat) / 937875319656483469646025)
def q11EdgeS005G021082F00LogP2 : Rat := ((295147872582300072993401072189266029834259921 : Rat) / 879610115220751048455955573832433427538798300625)
def q11EdgeS005G021082F00LogP3 : Rat := ((5070601560893287682393319591750206300423095701761228781977245184281 : Rat) / 824964617985738145366072265019160058297374061882658019886357040286265625)
def q11EdgeS005G021082F00LogP4 : Rat := ((87112266689857639157967368006480716603159960582146962026925829745293590499037033786926241 : Rat) / 773713954798662935286158334861679161592290676696828865365734539069788027242393592506387875390625)
def q11EdgeS005G021082F00LogP5 : Rat := ((1496577263410143937570814973531283163321618248876160566367833838757943836537919378355685198135500881384897501801 : Rat) / 725647222679478002764756102560092118675521375793899065855247591747095641001889713716797397940947909179291457277353515625)
def q11EdgeS005G021082F00LogP6 : Rat := ((25711000189333445432542664594529946611448511970267597328261221134019402702020910976470383337770081033695048034653700133122405649486961 : Rat) / 680566620928354873080103953041451566355861083998071433774977527519555126531322237393076691546702305158251983259091871805622454139448008056640625)
theorem q11EdgeS005G021082F00LogH6_exact : hsum (q11EdgeS005G021082F00LogY ^ 2) 6 0 = q11EdgeS005G021082F00LogH6 := by
  have hBridge1 : q11EdgeS005G021082F00LogY = N3.frac (-131071996381) (968439631395) := by simp only [q11EdgeS005G021082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (968439631395 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (968439631395 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (937875319656483469646025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-131071996381 : Int) * (-131071996381 : Int) * (937875319656483469646025 : Int) = (17179868235300877097161 : Int) * 968439631395 * 968439631395 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082F00LogY * q11EdgeS005G021082F00LogY) = N3.frac (17179868235300877097161) (937875319656483469646025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F00LogY ^ 2) = (q11EdgeS005G021082F00LogY * q11EdgeS005G021082F00LogY) := pow_two q11EdgeS005G021082F00LogY
  have hBridge8 : (q11EdgeS005G021082F00LogY ^ 2) = N3.frac (17179868235300877097161) (937875319656483469646025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G021082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G021082F00LogH5_exact : hsum (q11EdgeS005G021082F00LogY ^ 2) 5 1 = q11EdgeS005G021082F00LogH5 := by
  have hBridge1 : q11EdgeS005G021082F00LogY = N3.frac (-131071996381) (968439631395) := by simp only [q11EdgeS005G021082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (968439631395 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (968439631395 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (937875319656483469646025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-131071996381 : Int) * (-131071996381 : Int) * (937875319656483469646025 : Int) = (17179868235300877097161 : Int) * 968439631395 * 968439631395 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082F00LogY * q11EdgeS005G021082F00LogY) = N3.frac (17179868235300877097161) (937875319656483469646025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F00LogY ^ 2) = (q11EdgeS005G021082F00LogY * q11EdgeS005G021082F00LogY) := pow_two q11EdgeS005G021082F00LogY
  have hBridge8 : (q11EdgeS005G021082F00LogY ^ 2) = N3.frac (17179868235300877097161) (937875319656483469646025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (937875319656483469646025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17179868235300877097161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 937875319656483469646025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082F00LogY ^ 2) * q11EdgeS005G021082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G021082F00LogY ^ 2) * q11EdgeS005G021082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G021082F00LogY ^ 2) * q11EdgeS005G021082F00LogH6)) = q11EdgeS005G021082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082F00LogY ^ 2) 5 0 q11EdgeS005G021082F00LogH6 q11EdgeS005G021082F00LogH5 q11EdgeS005G021082F00LogH6_exact hBridge32
theorem q11EdgeS005G021082F00LogH4_exact : hsum (q11EdgeS005G021082F00LogY ^ 2) 4 2 = q11EdgeS005G021082F00LogH4 := by
  have hBridge1 : q11EdgeS005G021082F00LogY = N3.frac (-131071996381) (968439631395) := by simp only [q11EdgeS005G021082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (968439631395 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (968439631395 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (937875319656483469646025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-131071996381 : Int) * (-131071996381 : Int) * (937875319656483469646025 : Int) = (17179868235300877097161 : Int) * 968439631395 * 968439631395 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082F00LogY * q11EdgeS005G021082F00LogY) = N3.frac (17179868235300877097161) (937875319656483469646025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F00LogY ^ 2) = (q11EdgeS005G021082F00LogY * q11EdgeS005G021082F00LogY) := pow_two q11EdgeS005G021082F00LogY
  have hBridge8 : (q11EdgeS005G021082F00LogY ^ 2) = N3.frac (17179868235300877097161) (937875319656483469646025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F00LogH4 = N3.frac (129274658399247235308404) (1146292057357924240678475) := by simp only [q11EdgeS005G021082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (937875319656483469646025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10316628516221318166106275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17179868235300877097161 : Int) * (1 : Int) * (10316628516221318166106275 : Int) = (17179868235300877097161 : Int) * 937875319656483469646025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082F00LogY ^ 2) * q11EdgeS005G021082F00LogH5) = N3.frac (17179868235300877097161) (10316628516221318166106275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10316628516221318166106275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1146292057357924240678475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10316628516221318166106275 + (17179868235300877097161 : Int) * 9) * (1146292057357924240678475 : Int) = (129274658399247235308404 : Int) * 9 * 10316628516221318166106275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G021082F00LogY ^ 2) * q11EdgeS005G021082F00LogH5)) = N3.frac (129274658399247235308404) (1146292057357924240678475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1146292057357924240678475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1146292057357924240678475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (129274658399247235308404 : Int) * 1146292057357924240678475 = (129274658399247235308404 : Int) * 1146292057357924240678475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G021082F00LogY ^ 2) * q11EdgeS005G021082F00LogH5)) = q11EdgeS005G021082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082F00LogY ^ 2) 4 1 q11EdgeS005G021082F00LogH5 q11EdgeS005G021082F00LogH4 q11EdgeS005G021082F00LogH5_exact hBridge32
theorem q11EdgeS005G021082F00LogH3_exact : hsum (q11EdgeS005G021082F00LogY ^ 2) 3 3 = q11EdgeS005G021082F00LogH3 := by
  have hBridge1 : q11EdgeS005G021082F00LogY = N3.frac (-131071996381) (968439631395) := by simp only [q11EdgeS005G021082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (968439631395 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (968439631395 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (937875319656483469646025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-131071996381 : Int) * (-131071996381 : Int) * (937875319656483469646025 : Int) = (17179868235300877097161 : Int) * 968439631395 * 968439631395 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082F00LogY * q11EdgeS005G021082F00LogY) = N3.frac (17179868235300877097161) (937875319656483469646025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F00LogY ^ 2) = (q11EdgeS005G021082F00LogY * q11EdgeS005G021082F00LogY) := pow_two q11EdgeS005G021082F00LogY
  have hBridge8 : (q11EdgeS005G021082F00LogY ^ 2) = N3.frac (17179868235300877097161) (937875319656483469646025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F00LogH3 = N3.frac (1090625480896489476614362383496032800314841699183) (7525553207999758970123175465010819324498607683125) := by simp only [q11EdgeS005G021082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082F00LogH4 = N3.frac (129274658399247235308404) (1146292057357924240678475) := by simp only [q11EdgeS005G021082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (937875319656483469646025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1146292057357924240678475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1075079029714251281446167923572974189214086811875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17179868235300877097161 : Int) * (129274658399247235308404 : Int) * (1075079029714251281446167923572974189214086811875 : Int) = (2220921597462599309742065703294087300107841044 : Int) * 937875319656483469646025 * 1146292057357924240678475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082F00LogY ^ 2) * q11EdgeS005G021082F00LogH4) = N3.frac (2220921597462599309742065703294087300107841044) (1075079029714251281446167923572974189214086811875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1075079029714251281446167923572974189214086811875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7525553207999758970123175465010819324498607683125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1075079029714251281446167923572974189214086811875 + (2220921597462599309742065703294087300107841044 : Int) * 7) * (7525553207999758970123175465010819324498607683125 : Int) = (1090625480896489476614362383496032800314841699183 : Int) * 7 * 1075079029714251281446167923572974189214086811875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G021082F00LogY ^ 2) * q11EdgeS005G021082F00LogH4)) = N3.frac (1090625480896489476614362383496032800314841699183) (7525553207999758970123175465010819324498607683125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7525553207999758970123175465010819324498607683125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7525553207999758970123175465010819324498607683125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1090625480896489476614362383496032800314841699183 : Int) * 7525553207999758970123175465010819324498607683125 = (1090625480896489476614362383496032800314841699183 : Int) * 7525553207999758970123175465010819324498607683125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G021082F00LogY ^ 2) * q11EdgeS005G021082F00LogH4)) = q11EdgeS005G021082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082F00LogY ^ 2) 3 2 q11EdgeS005G021082F00LogH4 q11EdgeS005G021082F00LogH3 q11EdgeS005G021082F00LogH4_exact hBridge32
theorem q11EdgeS005G021082F00LogH2_exact : hsum (q11EdgeS005G021082F00LogY ^ 2) 2 4 = q11EdgeS005G021082F00LogH2 := by
  have hBridge1 : q11EdgeS005G021082F00LogY = N3.frac (-131071996381) (968439631395) := by simp only [q11EdgeS005G021082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (968439631395 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (968439631395 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (937875319656483469646025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-131071996381 : Int) * (-131071996381 : Int) * (937875319656483469646025 : Int) = (17179868235300877097161 : Int) * 968439631395 * 968439631395 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082F00LogY * q11EdgeS005G021082F00LogY) = N3.frac (17179868235300877097161) (937875319656483469646025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F00LogY ^ 2) = (q11EdgeS005G021082F00LogY * q11EdgeS005G021082F00LogY) := pow_two q11EdgeS005G021082F00LogY
  have hBridge8 : (q11EdgeS005G021082F00LogY ^ 2) = N3.frac (17179868235300877097161) (937875319656483469646025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F00LogH2 = N3.frac (1430342926164793058515248912992315373233896529976447319383753575648485088) (7058030620544648577020840489608369387655311418329407503472165789115828125) := by simp only [q11EdgeS005G021082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082F00LogH3 = N3.frac (1090625480896489476614362383496032800314841699183) (7525553207999758970123175465010819324498607683125) := by simp only [q11EdgeS005G021082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (937875319656483469646025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7525553207999758970123175465010819324498607683125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7058030620544648577020840489608369387655311418329407503472165789115828125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17179868235300877097161 : Int) * (1090625480896489476614362383496032800314841699183 : Int) * (7058030620544648577020840489608369387655311418329407503472165789115828125 : Int) = (18736802055863343111080815070641495702834246310565818689320417825319463 : Int) * 937875319656483469646025 * 7525553207999758970123175465010819324498607683125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082F00LogY ^ 2) * q11EdgeS005G021082F00LogH3) = N3.frac (18736802055863343111080815070641495702834246310565818689320417825319463) (7058030620544648577020840489608369387655311418329407503472165789115828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7058030620544648577020840489608369387655311418329407503472165789115828125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7058030620544648577020840489608369387655311418329407503472165789115828125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7058030620544648577020840489608369387655311418329407503472165789115828125 + (18736802055863343111080815070641495702834246310565818689320417825319463 : Int) * 5) * (7058030620544648577020840489608369387655311418329407503472165789115828125 : Int) = (1430342926164793058515248912992315373233896529976447319383753575648485088 : Int) * 5 * 7058030620544648577020840489608369387655311418329407503472165789115828125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G021082F00LogY ^ 2) * q11EdgeS005G021082F00LogH3)) = N3.frac (1430342926164793058515248912992315373233896529976447319383753575648485088) (7058030620544648577020840489608369387655311418329407503472165789115828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7058030620544648577020840489608369387655311418329407503472165789115828125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7058030620544648577020840489608369387655311418329407503472165789115828125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1430342926164793058515248912992315373233896529976447319383753575648485088 : Int) * 7058030620544648577020840489608369387655311418329407503472165789115828125 = (1430342926164793058515248912992315373233896529976447319383753575648485088 : Int) * 7058030620544648577020840489608369387655311418329407503472165789115828125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G021082F00LogY ^ 2) * q11EdgeS005G021082F00LogH3)) = q11EdgeS005G021082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082F00LogY ^ 2) 2 3 q11EdgeS005G021082F00LogH3 q11EdgeS005G021082F00LogH2 q11EdgeS005G021082F00LogH3_exact hBridge32
theorem q11EdgeS005G021082F00LogH1_exact : hsum (q11EdgeS005G021082F00LogY ^ 2) 1 5 = q11EdgeS005G021082F00LogH1 := by
  have hBridge1 : q11EdgeS005G021082F00LogY = N3.frac (-131071996381) (968439631395) := by simp only [q11EdgeS005G021082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (968439631395 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (968439631395 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (937875319656483469646025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-131071996381 : Int) * (-131071996381 : Int) * (937875319656483469646025 : Int) = (17179868235300877097161 : Int) * 968439631395 * 968439631395 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082F00LogY * q11EdgeS005G021082F00LogY) = N3.frac (17179868235300877097161) (937875319656483469646025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F00LogY ^ 2) = (q11EdgeS005G021082F00LogY * q11EdgeS005G021082F00LogY) := pow_two q11EdgeS005G021082F00LogY
  have hBridge8 : (q11EdgeS005G021082F00LogY ^ 2) = N3.frac (17179868235300877097161) (937875319656483469646025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F00LogH1 = N3.frac (2231090677798992725588688735455425065718887384345300261412184618354569053877772339831844132119543) (6619552724388560668559354642705477271400709122850646959240173278708186455296034069221318489453125) := by simp only [q11EdgeS005G021082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082F00LogH2 = N3.frac (1430342926164793058515248912992315373233896529976447319383753575648485088) (7058030620544648577020840489608369387655311418329407503472165789115828125) := by simp only [q11EdgeS005G021082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (937875319656483469646025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7058030620544648577020840489608369387655311418329407503472165789115828125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6619552724388560668559354642705477271400709122850646959240173278708186455296034069221318489453125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17179868235300877097161 : Int) * (1430342926164793058515248912992315373233896529976447319383753575648485088 : Int) * (6619552724388560668559354642705477271400709122850646959240173278708186455296034069221318489453125 : Int) = (24573103002805836068903854553599308585317676728417941665460192118506902112427650091404635635168 : Int) * 937875319656483469646025 * 7058030620544648577020840489608369387655311418329407503472165789115828125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082F00LogY ^ 2) * q11EdgeS005G021082F00LogH2) = N3.frac (24573103002805836068903854553599308585317676728417941665460192118506902112427650091404635635168) (6619552724388560668559354642705477271400709122850646959240173278708186455296034069221318489453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6619552724388560668559354642705477271400709122850646959240173278708186455296034069221318489453125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6619552724388560668559354642705477271400709122850646959240173278708186455296034069221318489453125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6619552724388560668559354642705477271400709122850646959240173278708186455296034069221318489453125 + (24573103002805836068903854553599308585317676728417941665460192118506902112427650091404635635168 : Int) * 3) * (6619552724388560668559354642705477271400709122850646959240173278708186455296034069221318489453125 : Int) = (2231090677798992725588688735455425065718887384345300261412184618354569053877772339831844132119543 : Int) * 3 * 6619552724388560668559354642705477271400709122850646959240173278708186455296034069221318489453125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G021082F00LogY ^ 2) * q11EdgeS005G021082F00LogH2)) = N3.frac (2231090677798992725588688735455425065718887384345300261412184618354569053877772339831844132119543) (6619552724388560668559354642705477271400709122850646959240173278708186455296034069221318489453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6619552724388560668559354642705477271400709122850646959240173278708186455296034069221318489453125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6619552724388560668559354642705477271400709122850646959240173278708186455296034069221318489453125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2231090677798992725588688735455425065718887384345300261412184618354569053877772339831844132119543 : Int) * 6619552724388560668559354642705477271400709122850646959240173278708186455296034069221318489453125 = (2231090677798992725588688735455425065718887384345300261412184618354569053877772339831844132119543 : Int) * 6619552724388560668559354642705477271400709122850646959240173278708186455296034069221318489453125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G021082F00LogY ^ 2) * q11EdgeS005G021082F00LogH2)) = q11EdgeS005G021082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082F00LogY ^ 2) 1 4 q11EdgeS005G021082F00LogH2 q11EdgeS005G021082F00LogH1 q11EdgeS005G021082F00LogH2_exact hBridge32
theorem q11EdgeS005G021082F00LogH0_exact : hsum (q11EdgeS005G021082F00LogY ^ 2) 0 6 = q11EdgeS005G021082F00LogH0 := by
  have hBridge1 : q11EdgeS005G021082F00LogY = N3.frac (-131071996381) (968439631395) := by simp only [q11EdgeS005G021082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (968439631395 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (968439631395 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (937875319656483469646025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-131071996381 : Int) * (-131071996381 : Int) * (937875319656483469646025 : Int) = (17179868235300877097161 : Int) * 968439631395 * 968439631395 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082F00LogY * q11EdgeS005G021082F00LogY) = N3.frac (17179868235300877097161) (937875319656483469646025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F00LogY ^ 2) = (q11EdgeS005G021082F00LogY * q11EdgeS005G021082F00LogY) := pow_two q11EdgeS005G021082F00LogY
  have hBridge8 : (q11EdgeS005G021082F00LogY ^ 2) = N3.frac (17179868235300877097161) (937875319656483469646025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F00LogH0 = N3.frac (6246644971234462175915334080508932648569340901870297591261765371993547931109148899325632772982646949286362834499657995548) (6208315127368867356987357766347454793112793992903358674539340507169596039682834217354822182383665445200604690039580078125) := by simp only [q11EdgeS005G021082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082F00LogH1 = N3.frac (2231090677798992725588688735455425065718887384345300261412184618354569053877772339831844132119543) (6619552724388560668559354642705477271400709122850646959240173278708186455296034069221318489453125) := by simp only [q11EdgeS005G021082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (937875319656483469646025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6619552724388560668559354642705477271400709122850646959240173278708186455296034069221318489453125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6208315127368867356987357766347454793112793992903358674539340507169596039682834217354822182383665445200604690039580078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17179868235300877097161 : Int) * (2231090677798992725588688735455425065718887384345300261412184618354569053877772339831844132119543 : Int) * (6208315127368867356987357766347454793112793992903358674539340507169596039682834217354822182383665445200604690039580078125 : Int) = (38329843865594818927976314161477855456546908966938916722424864823951891426314681970810590598981504085758144460077917423 : Int) * 937875319656483469646025 * 6619552724388560668559354642705477271400709122850646959240173278708186455296034069221318489453125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082F00LogY ^ 2) * q11EdgeS005G021082F00LogH1) = N3.frac (38329843865594818927976314161477855456546908966938916722424864823951891426314681970810590598981504085758144460077917423) (6208315127368867356987357766347454793112793992903358674539340507169596039682834217354822182383665445200604690039580078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6208315127368867356987357766347454793112793992903358674539340507169596039682834217354822182383665445200604690039580078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6208315127368867356987357766347454793112793992903358674539340507169596039682834217354822182383665445200604690039580078125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6208315127368867356987357766347454793112793992903358674539340507169596039682834217354822182383665445200604690039580078125 + (38329843865594818927976314161477855456546908966938916722424864823951891426314681970810590598981504085758144460077917423 : Int) * 1) * (6208315127368867356987357766347454793112793992903358674539340507169596039682834217354822182383665445200604690039580078125 : Int) = (6246644971234462175915334080508932648569340901870297591261765371993547931109148899325632772982646949286362834499657995548 : Int) * 1 * 6208315127368867356987357766347454793112793992903358674539340507169596039682834217354822182383665445200604690039580078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G021082F00LogY ^ 2) * q11EdgeS005G021082F00LogH1)) = N3.frac (6246644971234462175915334080508932648569340901870297591261765371993547931109148899325632772982646949286362834499657995548) (6208315127368867356987357766347454793112793992903358674539340507169596039682834217354822182383665445200604690039580078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6208315127368867356987357766347454793112793992903358674539340507169596039682834217354822182383665445200604690039580078125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6208315127368867356987357766347454793112793992903358674539340507169596039682834217354822182383665445200604690039580078125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6246644971234462175915334080508932648569340901870297591261765371993547931109148899325632772982646949286362834499657995548 : Int) * 6208315127368867356987357766347454793112793992903358674539340507169596039682834217354822182383665445200604690039580078125 = (6246644971234462175915334080508932648569340901870297591261765371993547931109148899325632772982646949286362834499657995548 : Int) * 6208315127368867356987357766347454793112793992903358674539340507169596039682834217354822182383665445200604690039580078125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G021082F00LogY ^ 2) * q11EdgeS005G021082F00LogH1)) = q11EdgeS005G021082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082F00LogY ^ 2) 0 5 q11EdgeS005G021082F00LogH1 q11EdgeS005G021082F00LogH0 q11EdgeS005G021082F00LogH1_exact hBridge32
theorem q11EdgeS005G021082F00LogP0_exact : (q11EdgeS005G021082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G021082F00LogP0 := by
  have hBridge1 : q11EdgeS005G021082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G021082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G021082F00LogP1_exact : (q11EdgeS005G021082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G021082F00LogP1 := by
  have hBridge1 : q11EdgeS005G021082F00LogP1 = N3.frac (17179868235300877097161) (937875319656483469646025) := by simp only [q11EdgeS005G021082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082F00LogY = N3.frac (-131071996381) (968439631395) := by simp only [q11EdgeS005G021082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (968439631395 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (968439631395 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (937875319656483469646025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-131071996381 : Int) * (-131071996381 : Int) * (937875319656483469646025 : Int) = (17179868235300877097161 : Int) * 968439631395 * 968439631395 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082F00LogY * q11EdgeS005G021082F00LogY) = N3.frac (17179868235300877097161) (937875319656483469646025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F00LogY ^ 2) = (q11EdgeS005G021082F00LogY * q11EdgeS005G021082F00LogY) := pow_two q11EdgeS005G021082F00LogY
  have hBridge10 : (q11EdgeS005G021082F00LogY ^ 2) = N3.frac (17179868235300877097161) (937875319656483469646025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (937875319656483469646025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (937875319656483469646025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (17179868235300877097161 : Int) * (937875319656483469646025 : Int) = (17179868235300877097161 : Int) * 1 * 937875319656483469646025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082F00LogP0 * (q11EdgeS005G021082F00LogY ^ 2)) = N3.frac (17179868235300877097161) (937875319656483469646025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (937875319656483469646025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (937875319656483469646025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17179868235300877097161 : Int) * 937875319656483469646025 = (17179868235300877097161 : Int) * 937875319656483469646025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082F00LogP0 * (q11EdgeS005G021082F00LogY ^ 2)) = q11EdgeS005G021082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F00LogY ^ 2) 0 q11EdgeS005G021082F00LogP0 q11EdgeS005G021082F00LogP1 q11EdgeS005G021082F00LogP0_exact hBridge19
theorem q11EdgeS005G021082F00LogP2_exact : (q11EdgeS005G021082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G021082F00LogP2 := by
  have hBridge1 : q11EdgeS005G021082F00LogP2 = N3.frac (295147872582300072993401072189266029834259921) (879610115220751048455955573832433427538798300625) := by simp only [q11EdgeS005G021082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082F00LogP1 = N3.frac (17179868235300877097161) (937875319656483469646025) := by simp only [q11EdgeS005G021082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082F00LogY = N3.frac (-131071996381) (968439631395) := by simp only [q11EdgeS005G021082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (968439631395 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (968439631395 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (937875319656483469646025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-131071996381 : Int) * (-131071996381 : Int) * (937875319656483469646025 : Int) = (17179868235300877097161 : Int) * 968439631395 * 968439631395 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082F00LogY * q11EdgeS005G021082F00LogY) = N3.frac (17179868235300877097161) (937875319656483469646025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F00LogY ^ 2) = (q11EdgeS005G021082F00LogY * q11EdgeS005G021082F00LogY) := pow_two q11EdgeS005G021082F00LogY
  have hBridge10 : (q11EdgeS005G021082F00LogY ^ 2) = N3.frac (17179868235300877097161) (937875319656483469646025) := hBridge9.trans hBridge8
  have hInt11 : (937875319656483469646025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (937875319656483469646025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (879610115220751048455955573832433427538798300625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17179868235300877097161 : Int) * (17179868235300877097161 : Int) * (879610115220751048455955573832433427538798300625 : Int) = (295147872582300072993401072189266029834259921 : Int) * 937875319656483469646025 * 937875319656483469646025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082F00LogP1 * (q11EdgeS005G021082F00LogY ^ 2)) = N3.frac (295147872582300072993401072189266029834259921) (879610115220751048455955573832433427538798300625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (879610115220751048455955573832433427538798300625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (879610115220751048455955573832433427538798300625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (295147872582300072993401072189266029834259921 : Int) * 879610115220751048455955573832433427538798300625 = (295147872582300072993401072189266029834259921 : Int) * 879610115220751048455955573832433427538798300625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082F00LogP1 * (q11EdgeS005G021082F00LogY ^ 2)) = q11EdgeS005G021082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F00LogY ^ 2) 1 q11EdgeS005G021082F00LogP1 q11EdgeS005G021082F00LogP2 q11EdgeS005G021082F00LogP1_exact hBridge19
theorem q11EdgeS005G021082F00LogP3_exact : (q11EdgeS005G021082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G021082F00LogP3 := by
  have hBridge1 : q11EdgeS005G021082F00LogP3 = N3.frac (5070601560893287682393319591750206300423095701761228781977245184281) (824964617985738145366072265019160058297374061882658019886357040286265625) := by simp only [q11EdgeS005G021082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082F00LogP2 = N3.frac (295147872582300072993401072189266029834259921) (879610115220751048455955573832433427538798300625) := by simp only [q11EdgeS005G021082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082F00LogY = N3.frac (-131071996381) (968439631395) := by simp only [q11EdgeS005G021082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (968439631395 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (968439631395 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (937875319656483469646025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-131071996381 : Int) * (-131071996381 : Int) * (937875319656483469646025 : Int) = (17179868235300877097161 : Int) * 968439631395 * 968439631395 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082F00LogY * q11EdgeS005G021082F00LogY) = N3.frac (17179868235300877097161) (937875319656483469646025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F00LogY ^ 2) = (q11EdgeS005G021082F00LogY * q11EdgeS005G021082F00LogY) := pow_two q11EdgeS005G021082F00LogY
  have hBridge10 : (q11EdgeS005G021082F00LogY ^ 2) = N3.frac (17179868235300877097161) (937875319656483469646025) := hBridge9.trans hBridge8
  have hInt11 : (879610115220751048455955573832433427538798300625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (937875319656483469646025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (824964617985738145366072265019160058297374061882658019886357040286265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (295147872582300072993401072189266029834259921 : Int) * (17179868235300877097161 : Int) * (824964617985738145366072265019160058297374061882658019886357040286265625 : Int) = (5070601560893287682393319591750206300423095701761228781977245184281 : Int) * 879610115220751048455955573832433427538798300625 * 937875319656483469646025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082F00LogP2 * (q11EdgeS005G021082F00LogY ^ 2)) = N3.frac (5070601560893287682393319591750206300423095701761228781977245184281) (824964617985738145366072265019160058297374061882658019886357040286265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (824964617985738145366072265019160058297374061882658019886357040286265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (824964617985738145366072265019160058297374061882658019886357040286265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5070601560893287682393319591750206300423095701761228781977245184281 : Int) * 824964617985738145366072265019160058297374061882658019886357040286265625 = (5070601560893287682393319591750206300423095701761228781977245184281 : Int) * 824964617985738145366072265019160058297374061882658019886357040286265625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082F00LogP2 * (q11EdgeS005G021082F00LogY ^ 2)) = q11EdgeS005G021082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F00LogY ^ 2) 2 q11EdgeS005G021082F00LogP2 q11EdgeS005G021082F00LogP3 q11EdgeS005G021082F00LogP2_exact hBridge19
theorem q11EdgeS005G021082F00LogP4_exact : (q11EdgeS005G021082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G021082F00LogP4 := by
  have hBridge1 : q11EdgeS005G021082F00LogP4 = N3.frac (87112266689857639157967368006480716603159960582146962026925829745293590499037033786926241) (773713954798662935286158334861679161592290676696828865365734539069788027242393592506387875390625) := by simp only [q11EdgeS005G021082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082F00LogP3 = N3.frac (5070601560893287682393319591750206300423095701761228781977245184281) (824964617985738145366072265019160058297374061882658019886357040286265625) := by simp only [q11EdgeS005G021082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082F00LogY = N3.frac (-131071996381) (968439631395) := by simp only [q11EdgeS005G021082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (968439631395 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (968439631395 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (937875319656483469646025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-131071996381 : Int) * (-131071996381 : Int) * (937875319656483469646025 : Int) = (17179868235300877097161 : Int) * 968439631395 * 968439631395 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082F00LogY * q11EdgeS005G021082F00LogY) = N3.frac (17179868235300877097161) (937875319656483469646025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F00LogY ^ 2) = (q11EdgeS005G021082F00LogY * q11EdgeS005G021082F00LogY) := pow_two q11EdgeS005G021082F00LogY
  have hBridge10 : (q11EdgeS005G021082F00LogY ^ 2) = N3.frac (17179868235300877097161) (937875319656483469646025) := hBridge9.trans hBridge8
  have hInt11 : (824964617985738145366072265019160058297374061882658019886357040286265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (937875319656483469646025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (773713954798662935286158334861679161592290676696828865365734539069788027242393592506387875390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5070601560893287682393319591750206300423095701761228781977245184281 : Int) * (17179868235300877097161 : Int) * (773713954798662935286158334861679161592290676696828865365734539069788027242393592506387875390625 : Int) = (87112266689857639157967368006480716603159960582146962026925829745293590499037033786926241 : Int) * 824964617985738145366072265019160058297374061882658019886357040286265625 * 937875319656483469646025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082F00LogP3 * (q11EdgeS005G021082F00LogY ^ 2)) = N3.frac (87112266689857639157967368006480716603159960582146962026925829745293590499037033786926241) (773713954798662935286158334861679161592290676696828865365734539069788027242393592506387875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (773713954798662935286158334861679161592290676696828865365734539069788027242393592506387875390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (773713954798662935286158334861679161592290676696828865365734539069788027242393592506387875390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (87112266689857639157967368006480716603159960582146962026925829745293590499037033786926241 : Int) * 773713954798662935286158334861679161592290676696828865365734539069788027242393592506387875390625 = (87112266689857639157967368006480716603159960582146962026925829745293590499037033786926241 : Int) * 773713954798662935286158334861679161592290676696828865365734539069788027242393592506387875390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082F00LogP3 * (q11EdgeS005G021082F00LogY ^ 2)) = q11EdgeS005G021082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F00LogY ^ 2) 3 q11EdgeS005G021082F00LogP3 q11EdgeS005G021082F00LogP4 q11EdgeS005G021082F00LogP3_exact hBridge19
theorem q11EdgeS005G021082F00LogP5_exact : (q11EdgeS005G021082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G021082F00LogP5 := by
  have hBridge1 : q11EdgeS005G021082F00LogP5 = N3.frac (1496577263410143937570814973531283163321618248876160566367833838757943836537919378355685198135500881384897501801) (725647222679478002764756102560092118675521375793899065855247591747095641001889713716797397940947909179291457277353515625) := by simp only [q11EdgeS005G021082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082F00LogP4 = N3.frac (87112266689857639157967368006480716603159960582146962026925829745293590499037033786926241) (773713954798662935286158334861679161592290676696828865365734539069788027242393592506387875390625) := by simp only [q11EdgeS005G021082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082F00LogY = N3.frac (-131071996381) (968439631395) := by simp only [q11EdgeS005G021082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (968439631395 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (968439631395 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (937875319656483469646025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-131071996381 : Int) * (-131071996381 : Int) * (937875319656483469646025 : Int) = (17179868235300877097161 : Int) * 968439631395 * 968439631395 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082F00LogY * q11EdgeS005G021082F00LogY) = N3.frac (17179868235300877097161) (937875319656483469646025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F00LogY ^ 2) = (q11EdgeS005G021082F00LogY * q11EdgeS005G021082F00LogY) := pow_two q11EdgeS005G021082F00LogY
  have hBridge10 : (q11EdgeS005G021082F00LogY ^ 2) = N3.frac (17179868235300877097161) (937875319656483469646025) := hBridge9.trans hBridge8
  have hInt11 : (773713954798662935286158334861679161592290676696828865365734539069788027242393592506387875390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (937875319656483469646025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (725647222679478002764756102560092118675521375793899065855247591747095641001889713716797397940947909179291457277353515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (87112266689857639157967368006480716603159960582146962026925829745293590499037033786926241 : Int) * (17179868235300877097161 : Int) * (725647222679478002764756102560092118675521375793899065855247591747095641001889713716797397940947909179291457277353515625 : Int) = (1496577263410143937570814973531283163321618248876160566367833838757943836537919378355685198135500881384897501801 : Int) * 773713954798662935286158334861679161592290676696828865365734539069788027242393592506387875390625 * 937875319656483469646025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082F00LogP4 * (q11EdgeS005G021082F00LogY ^ 2)) = N3.frac (1496577263410143937570814973531283163321618248876160566367833838757943836537919378355685198135500881384897501801) (725647222679478002764756102560092118675521375793899065855247591747095641001889713716797397940947909179291457277353515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (725647222679478002764756102560092118675521375793899065855247591747095641001889713716797397940947909179291457277353515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (725647222679478002764756102560092118675521375793899065855247591747095641001889713716797397940947909179291457277353515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1496577263410143937570814973531283163321618248876160566367833838757943836537919378355685198135500881384897501801 : Int) * 725647222679478002764756102560092118675521375793899065855247591747095641001889713716797397940947909179291457277353515625 = (1496577263410143937570814973531283163321618248876160566367833838757943836537919378355685198135500881384897501801 : Int) * 725647222679478002764756102560092118675521375793899065855247591747095641001889713716797397940947909179291457277353515625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082F00LogP4 * (q11EdgeS005G021082F00LogY ^ 2)) = q11EdgeS005G021082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F00LogY ^ 2) 4 q11EdgeS005G021082F00LogP4 q11EdgeS005G021082F00LogP5 q11EdgeS005G021082F00LogP4_exact hBridge19
theorem q11EdgeS005G021082F00LogP6_exact : (q11EdgeS005G021082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G021082F00LogP6 := by
  have hBridge1 : q11EdgeS005G021082F00LogP6 = N3.frac (25711000189333445432542664594529946611448511970267597328261221134019402702020910976470383337770081033695048034653700133122405649486961) (680566620928354873080103953041451566355861083998071433774977527519555126531322237393076691546702305158251983259091871805622454139448008056640625) := by simp only [q11EdgeS005G021082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082F00LogP5 = N3.frac (1496577263410143937570814973531283163321618248876160566367833838757943836537919378355685198135500881384897501801) (725647222679478002764756102560092118675521375793899065855247591747095641001889713716797397940947909179291457277353515625) := by simp only [q11EdgeS005G021082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082F00LogY = N3.frac (-131071996381) (968439631395) := by simp only [q11EdgeS005G021082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (968439631395 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (968439631395 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (937875319656483469646025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-131071996381 : Int) * (-131071996381 : Int) * (937875319656483469646025 : Int) = (17179868235300877097161 : Int) * 968439631395 * 968439631395 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082F00LogY * q11EdgeS005G021082F00LogY) = N3.frac (17179868235300877097161) (937875319656483469646025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F00LogY ^ 2) = (q11EdgeS005G021082F00LogY * q11EdgeS005G021082F00LogY) := pow_two q11EdgeS005G021082F00LogY
  have hBridge10 : (q11EdgeS005G021082F00LogY ^ 2) = N3.frac (17179868235300877097161) (937875319656483469646025) := hBridge9.trans hBridge8
  have hInt11 : (725647222679478002764756102560092118675521375793899065855247591747095641001889713716797397940947909179291457277353515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (937875319656483469646025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (680566620928354873080103953041451566355861083998071433774977527519555126531322237393076691546702305158251983259091871805622454139448008056640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1496577263410143937570814973531283163321618248876160566367833838757943836537919378355685198135500881384897501801 : Int) * (17179868235300877097161 : Int) * (680566620928354873080103953041451566355861083998071433774977527519555126531322237393076691546702305158251983259091871805622454139448008056640625 : Int) = (25711000189333445432542664594529946611448511970267597328261221134019402702020910976470383337770081033695048034653700133122405649486961 : Int) * 725647222679478002764756102560092118675521375793899065855247591747095641001889713716797397940947909179291457277353515625 * 937875319656483469646025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082F00LogP5 * (q11EdgeS005G021082F00LogY ^ 2)) = N3.frac (25711000189333445432542664594529946611448511970267597328261221134019402702020910976470383337770081033695048034653700133122405649486961) (680566620928354873080103953041451566355861083998071433774977527519555126531322237393076691546702305158251983259091871805622454139448008056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (680566620928354873080103953041451566355861083998071433774977527519555126531322237393076691546702305158251983259091871805622454139448008056640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (680566620928354873080103953041451566355861083998071433774977527519555126531322237393076691546702305158251983259091871805622454139448008056640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (25711000189333445432542664594529946611448511970267597328261221134019402702020910976470383337770081033695048034653700133122405649486961 : Int) * 680566620928354873080103953041451566355861083998071433774977527519555126531322237393076691546702305158251983259091871805622454139448008056640625 = (25711000189333445432542664594529946611448511970267597328261221134019402702020910976470383337770081033695048034653700133122405649486961 : Int) * 680566620928354873080103953041451566355861083998071433774977527519555126531322237393076691546702305158251983259091871805622454139448008056640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082F00LogP5 * (q11EdgeS005G021082F00LogY ^ 2)) = q11EdgeS005G021082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F00LogY ^ 2) 5 q11EdgeS005G021082F00LogP5 q11EdgeS005G021082F00LogP6 q11EdgeS005G021082F00LogP5_exact hBridge19
def q11EdgeS005G021082F00LogPositive : QI := ⟨((57832799595 : Rat) / 137438953472), ((462662396785 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G021082F00LogPositive_exact : logPos q11EdgeS005G021082F00LogArgument q11EdgeS005G021082F00LogK = q11EdgeS005G021082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G021082F00LogArgument q11EdgeS005G021082F00LogK q11EdgeS005G021082F00LogDown q11EdgeS005G021082F00LogUp q11EdgeS005G021082F00LogY q11EdgeS005G021082F00LogH0 q11EdgeS005G021082F00LogP6 q11EdgeS005G021082F00LogPositive
    q11EdgeS005G021082F00LogDown_exact q11EdgeS005G021082F00LogUp_exact q11EdgeS005G021082F00LogY_exact q11EdgeS005G021082F00LogH0_exact q11EdgeS005G021082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082F00LogDown = N3.frac (418683817507) (549755813888) := by simp only [q11EdgeS005G021082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G021082F00LogUp = N3.frac (837367635015) (1099511627776) := by simp only [q11EdgeS005G021082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G021082F00LogY = N3.frac (-131071996381) (968439631395) := by simp only [q11EdgeS005G021082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G021082F00LogH0 = N3.frac (6246644971234462175915334080508932648569340901870297591261765371993547931109148899325632772982646949286362834499657995548) (6208315127368867356987357766347454793112793992903358674539340507169596039682834217354822182383665445200604690039580078125) := by simp only [q11EdgeS005G021082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G021082F00LogP6 = N3.frac (25711000189333445432542664594529946611448511970267597328261221134019402702020910976470383337770081033695048034653700133122405649486961) (680566620928354873080103953041451566355861083998071433774977527519555126531322237393076691546702305158251983259091871805622454139448008056640625) := by simp only [q11EdgeS005G021082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (418683817507 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G021082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (968439631395 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-131071996381 : Int) * 1 < (0 : Int) * 968439631395 := by decide +kernel
  have hBridge16 : q11EdgeS005G021082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G021082F00LogY) = N3.frac (131071996381) (968439631395) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-131071996381) (968439631395))
  have hInt18 : (968439631395 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (6208315127368867356987357766347454793112793992903358674539340507169596039682834217354822182383665445200604690039580078125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6012378413533108379399484632916519655338580199145898920628354692189715943421495762163997306233406426219072177853039158819960302734375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-131071996381 : Int) * (6246644971234462175915334080508932648569340901870297591261765371993547931109148899325632772982646949286362834499657995548 : Int) * (6012378413533108379399484632916519655338580199145898920628354692189715943421495762163997306233406426219072177853039158819960302734375 : Int) = (-818760227063035275424056053962872782751453395517498922013255128061609433181688401848399472160916495512662839976192074738205170111788 : Int) * 968439631395 * 6208315127368867356987357766347454793112793992903358674539340507169596039682834217354822182383665445200604690039580078125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082F00LogY * q11EdgeS005G021082F00LogH0) = N3.frac (-818760227063035275424056053962872782751453395517498922013255128061609433181688401848399472160916495512662839976192074738205170111788) (6012378413533108379399484632916519655338580199145898920628354692189715943421495762163997306233406426219072177853039158819960302734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (6012378413533108379399484632916519655338580199145898920628354692189715943421495762163997306233406426219072177853039158819960302734375 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6012378413533108379399484632916519655338580199145898920628354692189715943421495762163997306233406426219072177853039158819960302734375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-818760227063035275424056053962872782751453395517498922013255128061609433181688401848399472160916495512662839976192074738205170111788 : Int) * (6012378413533108379399484632916519655338580199145898920628354692189715943421495762163997306233406426219072177853039158819960302734375 : Int) = (-1637520454126070550848112107925745565502906791034997844026510256123218866363376803696798944321832991025325679952384149476410340223576 : Int) * 1 * 6012378413533108379399484632916519655338580199145898920628354692189715943421495762163997306233406426219072177853039158819960302734375 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G021082F00LogY * q11EdgeS005G021082F00LogH0)) = N3.frac (-1637520454126070550848112107925745565502906791034997844026510256123218866363376803696798944321832991025325679952384149476410340223576) (6012378413533108379399484632916519655338580199145898920628354692189715943421495762163997306233406426219072177853039158819960302734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (968439631395 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (680566620928354873080103953041451566355861083998071433774977527519555126531322237393076691546702305158251983259091871805622454139448008056640625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (659087687511596685989447880591745744077415491584917432215918390125446435392376292502917876886454492835254357809962643113877602575342320851140037156982421875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (131071996381 : Int) * (25711000189333445432542664594529946611448511970267597328261221134019402702020910976470383337770081033695048034653700133122405649486961 : Int) * (659087687511596685989447880591745744077415491584917432215918390125446435392376292502917876886454492835254357809962643113877602575342320851140037156982421875 : Int) = (3369992123768203674536493113362325994651902574134749696611420045500831866943066464894249261001882761858554075055750946436879171519568906698688141 : Int) * 968439631395 * 680566620928354873080103953041451566355861083998071433774977527519555126531322237393076691546702305158251983259091871805622454139448008056640625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G021082F00LogY) * q11EdgeS005G021082F00LogP6) = N3.frac (3369992123768203674536493113362325994651902574134749696611420045500831866943066464894249261001882761858554075055750946436879171519568906698688141) (659087687511596685989447880591745744077415491584917432215918390125446435392376292502917876886454492835254357809962643113877602575342320851140037156982421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (968439631395 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (968439631395 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (937875319656483469646025 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-131071996381 : Int) * (-131071996381 : Int) * (937875319656483469646025 : Int) = (17179868235300877097161 : Int) * 968439631395 * 968439631395 := by decide +kernel
  have hBridge37 : (q11EdgeS005G021082F00LogY * q11EdgeS005G021082F00LogY) = N3.frac (17179868235300877097161) (937875319656483469646025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G021082F00LogY ^ 2) = (q11EdgeS005G021082F00LogY * q11EdgeS005G021082F00LogY) := pow_two q11EdgeS005G021082F00LogY
  have hBridge39 : (q11EdgeS005G021082F00LogY ^ 2) = N3.frac (17179868235300877097161) (937875319656483469646025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (937875319656483469646025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (937875319656483469646025 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 937875319656483469646025 - (17179868235300877097161 : Int) * 1) * (937875319656483469646025 : Int) = (920695451421182592548864 : Int) * 1 * 937875319656483469646025 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G021082F00LogY ^ 2)) = N3.frac (920695451421182592548864) (937875319656483469646025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (659087687511596685989447880591745744077415491584917432215918390125446435392376292502917876886454492835254357809962643113877602575342320851140037156982421875 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (937875319656483469646025 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (647014611922929216280494718116834722508582738985852096150780901614033721440589514203553205054366948680644919350203721821628981128349176013468467200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (920695451421182592548864 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (3369992123768203674536493113362325994651902574134749696611420045500831866943066464894249261001882761858554075055750946436879171519568906698688141 : Int) * 937875319656483469646025 * (647014611922929216280494718116834722508582738985852096150780901614033721440589514203553205054366948680644919350203721821628981128349176013468467200000000000 : Int) = (3369992123768203674536493113362325994651902574134749696611420045500831866943066464894249261001882761858554075055750946436879171519568906698688141 : Int) * 659087687511596685989447880591745744077415491584917432215918390125446435392376292502917876886454492835254357809962643113877602575342320851140037156982421875 * (920695451421182592548864 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G021082F00LogY) * q11EdgeS005G021082F00LogP6) / ((1 : Rat) - (q11EdgeS005G021082F00LogY ^ 2))) = N3.frac (3369992123768203674536493113362325994651902574134749696611420045500831866943066464894249261001882761858554075055750946436879171519568906698688141) (647014611922929216280494718116834722508582738985852096150780901614033721440589514203553205054366948680644919350203721821628981128349176013468467200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (647014611922929216280494718116834722508582738985852096150780901614033721440589514203553205054366948680644919350203721821628981128349176013468467200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (323507305961464608140247359058417361254291369492926048075390450807016860720294757101776602527183474340322459675101860910814490564174588006734233600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (3369992123768203674536493113362325994651902574134749696611420045500831866943066464894249261001882761858554075055750946436879171519568906698688141 : Int) * (323507305961464608140247359058417361254291369492926048075390450807016860720294757101776602527183474340322459675101860910814490564174588006734233600000000000 : Int) = (3369992123768203674536493113362325994651902574134749696611420045500831866943066464894249261001882761858554075055750946436879171519568906698688141 : Int) * 1 * 647014611922929216280494718116834722508582738985852096150780901614033721440589514203553205054366948680644919350203721821628981128349176013468467200000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G021082F00LogY) * q11EdgeS005G021082F00LogP6) / ((1 : Rat) - (q11EdgeS005G021082F00LogY ^ 2)))) = N3.frac (3369992123768203674536493113362325994651902574134749696611420045500831866943066464894249261001882761858554075055750946436879171519568906698688141) (323507305961464608140247359058417361254291369492926048075390450807016860720294757101776602527183474340322459675101860910814490564174588006734233600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G021082F00LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G021082F00LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G021082F00LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G021082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((837367635015 : Int) * 549755813888 - (418683817507 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G021082F00LogUp - q11EdgeS005G021082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (837367635014 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (418683817507 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (837367635014 : Int) = (1 : Int) * 1099511627776 * (418683817507 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G021082F00LogUp - q11EdgeS005G021082F00LogDown) / q11EdgeS005G021082F00LogDown) = N3.frac (1) (837367635014) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6012378413533108379399484632916519655338580199145898920628354692189715943421495762163997306233406426219072177853039158819960302734375 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (323507305961464608140247359058417361254291369492926048075390450807016860720294757101776602527183474340322459675101860910814490564174588006734233600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (4982012511806554965359809329499627363316087090191061140361012942428059655092539259367359678918625504840965878996568658026543154688288655303707197440000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-1637520454126070550848112107925745565502906791034997844026510256123218866363376803696798944321832991025325679952384149476410340223576 : Int) * 323507305961464608140247359058417361254291369492926048075390450807016860720294757101776602527183474340322459675101860910814490564174588006734233600000000000 - (3369992123768203674536493113362325994651902574134749696611420045500831866943066464894249261001882761858554075055750946436879171519568906698688141 : Int) * 6012378413533108379399484632916519655338580199145898920628354692189715943421495762163997306233406426219072177853039158819960302734375) * (4982012511806554965359809329499627363316087090191061140361012942428059655092539259367359678918625504840965878996568658026543154688288655303707197440000000000 : Int) = (-1356891870402618080908409609645666001562636467456295218614728278778076450612131900158768468057439228667211897340375672761918845414833602171169036912078133269 : Int) * 6012378413533108379399484632916519655338580199145898920628354692189715943421495762163997306233406426219072177853039158819960302734375 * 323507305961464608140247359058417361254291369492926048075390450807016860720294757101776602527183474340322459675101860910814490564174588006734233600000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G021082F00LogY * q11EdgeS005G021082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082F00LogY) * q11EdgeS005G021082F00LogP6) / ((1 : Rat) - (q11EdgeS005G021082F00LogY ^ 2))))) = N3.frac (-1356891870402618080908409609645666001562636467456295218614728278778076450612131900158768468057439228667211897340375672761918845414833602171169036912078133269) (4982012511806554965359809329499627363316087090191061140361012942428059655092539259367359678918625504840965878996568658026543154688288655303707197440000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G021082F00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4982012511806554965359809329499627363316087090191061140361012942428059655092539259367359678918625504840965878996568658026543154688288655303707197440000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (243262329678054441667959439916973992349418314950735407244190085079495100346315393523796859322198510978562787060379329005202302475014094497251328000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-1356891870402618080908409609645666001562636467456295218614728278778076450612131900158768468057439228667211897340375672761918845414833602171169036912078133269 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 4982012511806554965359809329499627363316087090191061140361012942428059655092539259367359678918625504840965878996568658026543154688288655303707197440000000000) * (243262329678054441667959439916973992349418314950735407244190085079495100346315393523796859322198510978562787060379329005202302475014094497251328000000000000000000000 : Int) = (102362112093284508607843100496186897857106293822376500631095944340646860904221474479723226210224009793544896505607401988156099907500714142061754678681946811948765151 : Int) * 4982012511806554965359809329499627363316087090191061140361012942428059655092539259367359678918625504840965878996568658026543154688288655303707197440000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G021082F00LogY * q11EdgeS005G021082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082F00LogY) * q11EdgeS005G021082F00LogP6) / ((1 : Rat) - (q11EdgeS005G021082F00LogY ^ 2))))) + ((q11EdgeS005G021082F00LogK : Rat) * L2.lo)) = N3.frac (102362112093284508607843100496186897857106293822376500631095944340646860904221474479723226210224009793544896505607401988156099907500714142061754678681946811948765151) (243262329678054441667959439916973992349418314950735407244190085079495100346315393523796859322198510978562787060379329005202302475014094497251328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6012378413533108379399484632916519655338580199145898920628354692189715943421495762163997306233406426219072177853039158819960302734375 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (323507305961464608140247359058417361254291369492926048075390450807016860720294757101776602527183474340322459675101860910814490564174588006734233600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (24910062559032774826799046647498136816580435450955305701805064712140298275462696296836798394593127524204829394982843290132715773441443276518535987200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-1637520454126070550848112107925745565502906791034997844026510256123218866363376803696798944321832991025325679952384149476410340223576 : Int) * 323507305961464608140247359058417361254291369492926048075390450807016860720294757101776602527183474340322459675101860910814490564174588006734233600000000000 + (3369992123768203674536493113362325994651902574134749696611420045500831866943066464894249261001882761858554075055750946436879171519568906698688141 : Int) * 6012378413533108379399484632916519655338580199145898920628354692189715943421495762163997306233406426219072177853039158819960302734375) * (24910062559032774826799046647498136816580435450955305701805064712140298275462696296836798394593127524204829394982843290132715773441443276518535987200000000000 : Int) = (-6784459351494111617481744682349710068355384134105083096656889940612223566053531393284610104693481757141769541375661036251008581322888618441831572928792692631 : Int) * 6012378413533108379399484632916519655338580199145898920628354692189715943421495762163997306233406426219072177853039158819960302734375 * 323507305961464608140247359058417361254291369492926048075390450807016860720294757101776602527183474340322459675101860910814490564174588006734233600000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G021082F00LogY * q11EdgeS005G021082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082F00LogY) * q11EdgeS005G021082F00LogP6) / ((1 : Rat) - (q11EdgeS005G021082F00LogY ^ 2))))) = N3.frac (-6784459351494111617481744682349710068355384134105083096656889940612223566053531393284610104693481757141769541375661036251008581322888618441831572928792692631) (24910062559032774826799046647498136816580435450955305701805064712140298275462696296836798394593127524204829394982843290132715773441443276518535987200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (24910062559032774826799046647498136816580435450955305701805064712140298275462696296836798394593127524204829394982843290132715773441443276518535987200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (837367635014 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (24910062559032774826799046647498136816580435450955305701805064712140298275462696296836798394593127524204829394982843290132715773441443276518535987200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-6784459351494111617481744682349710068355384134105083096656889940612223566053531393284610104693481757141769541375661036251008581322888618441831572928792692631 : Int) * 837367635014 + (1 : Int) * 24910062559032774826799046647498136816580435450955305701805064712140298275462696296836798394593127524204829394982843290132715773441443276518535987200000000000) * (24910062559032774826799046647498136816580435450955305701805064712140298275462696296836798394593127524204829394982843290132715773441443276518535987200000000000 : Int) = (-6784459351464363557588533856272948581051873202500554003042599607560116769437955484236197177234016456204791468045794237221494253241985998912825288128792692631 : Int) * 24910062559032774826799046647498136816580435450955305701805064712140298275462696296836798394593127524204829394982843290132715773441443276518535987200000000000 * 837367635014 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G021082F00LogY * q11EdgeS005G021082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082F00LogY) * q11EdgeS005G021082F00LogP6) / ((1 : Rat) - (q11EdgeS005G021082F00LogY ^ 2))))) + ((q11EdgeS005G021082F00LogUp - q11EdgeS005G021082F00LogDown) / q11EdgeS005G021082F00LogDown)) = N3.frac (-6784459351464363557588533856272948581051873202500554003042599607560116769437955484236197177234016456204791468045794237221494253241985998912825288128792692631) (24910062559032774826799046647498136816580435450955305701805064712140298275462696296836798394593127524204829394982843290132715773441443276518535987200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G021082F00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (24910062559032774826799046647498136816580435450955305701805064712140298275462696296836798394593127524204829394982843290132715773441443276518535987200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (243262329678054441667959439916973992349418314950735407244190085079495100346315393523796859322198510978562787060379329005202302475014094497251328000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-6784459351464363557588533856272948581051873202500554003042599607560116769437955484236197177234016456204791468045794237221494253241985998912825288128792692631 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 24910062559032774826799046647498136816580435450955305701805064712140298275462696296836798394593127524204829394982843290132715773441443276518535987200000000000) * (243262329678054441667959439916973992349418314950735407244190085079495100346315393523796859322198510978562787060379329005202302475014094497251328000000000000000000000 : Int) = (102362112098643169222866774856679224044490162781638416908904755100229095174968633476498474856011533069209982609617922047846576501515995931448010657246784868496797729 : Int) * 24910062559032774826799046647498136816580435450955305701805064712140298275462696296836798394593127524204829394982843290132715773441443276518535987200000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G021082F00LogY * q11EdgeS005G021082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082F00LogY) * q11EdgeS005G021082F00LogP6) / ((1 : Rat) - (q11EdgeS005G021082F00LogY ^ 2))))) + ((q11EdgeS005G021082F00LogUp - q11EdgeS005G021082F00LogDown) / q11EdgeS005G021082F00LogDown)) + ((q11EdgeS005G021082F00LogK : Rat) * L2.hi)) = N3.frac (102362112098643169222866774856679224044490162781638416908904755100229095174968633476498474856011533069209982609617922047846576501515995931448010657246784868496797729) (243262329678054441667959439916973992349418314950735407244190085079495100346315393523796859322198510978562787060379329005202302475014094497251328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (243262329678054441667959439916973992349418314950735407244190085079495100346315393523796859322198510978562787060379329005202302475014094497251328000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (462662396760 : Int) * 243262329678054441667959439916973992349418314950735407244190085079495100346315393523796859322198510978562787060379329005202302475014094497251328000000000000000000000 ≤ (102362112093284508607843100496186897857106293822376500631095944340646860904221474479723226210224009793544896505607401988156099907500714142061754678681946811948765151 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (102362112093284508607843100496186897857106293822376500631095944340646860904221474479723226210224009793544896505607401988156099907500714142061754678681946811948765151 : Int) * 1099511627776 < ((462662396760 : Int)+1) * 243262329678054441667959439916973992349418314950735407244190085079495100346315393523796859322198510978562787060379329005202302475014094497251328000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G021082F00LogY * q11EdgeS005G021082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082F00LogY) * q11EdgeS005G021082F00LogP6) / ((1 : Rat) - (q11EdgeS005G021082F00LogY ^ 2))))) + ((q11EdgeS005G021082F00LogK : Rat) * L2.lo))) = N3.frac (462662396760) 1099511627776 := root129_rdn_cert (462662396760 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (243262329678054441667959439916973992349418314950735407244190085079495100346315393523796859322198510978562787060379329005202302475014094497251328000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((462662396785 : Int)-1) * 243262329678054441667959439916973992349418314950735407244190085079495100346315393523796859322198510978562787060379329005202302475014094497251328000000000000000000000 < (102362112098643169222866774856679224044490162781638416908904755100229095174968633476498474856011533069209982609617922047846576501515995931448010657246784868496797729 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (102362112098643169222866774856679224044490162781638416908904755100229095174968633476498474856011533069209982609617922047846576501515995931448010657246784868496797729 : Int) * 1099511627776 ≤ (462662396785 : Int) * 243262329678054441667959439916973992349418314950735407244190085079495100346315393523796859322198510978562787060379329005202302475014094497251328000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G021082F00LogY * q11EdgeS005G021082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082F00LogY) * q11EdgeS005G021082F00LogP6) / ((1 : Rat) - (q11EdgeS005G021082F00LogY ^ 2))))) + ((q11EdgeS005G021082F00LogUp - q11EdgeS005G021082F00LogDown) / q11EdgeS005G021082F00LogDown)) + ((q11EdgeS005G021082F00LogK : Rat) * L2.hi))) = N3.frac (462662396785) 1099511627776 := root129_rup_cert (462662396785 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G021082F00LogPositive.lo = N3.frac (57832799595) (137438953472) := by simp only [q11EdgeS005G021082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G021082F00LogPositive.hi = N3.frac (462662396785) (1099511627776) := by simp only [q11EdgeS005G021082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (462662396760 : Int) * 137438953472 = (57832799595 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G021082F00LogY * q11EdgeS005G021082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082F00LogY) * q11EdgeS005G021082F00LogP6) / ((1 : Rat) - (q11EdgeS005G021082F00LogY ^ 2))))) + ((q11EdgeS005G021082F00LogK : Rat) * L2.lo))) = q11EdgeS005G021082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (462662396785 : Int) * 1099511627776 = (462662396785 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G021082F00LogY * q11EdgeS005G021082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082F00LogY) * q11EdgeS005G021082F00LogP6) / ((1 : Rat) - (q11EdgeS005G021082F00LogY ^ 2))))) + ((q11EdgeS005G021082F00LogUp - q11EdgeS005G021082F00LogDown) / q11EdgeS005G021082F00LogDown)) + ((q11EdgeS005G021082F00LogK : Rat) * L2.hi))) = q11EdgeS005G021082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G021082F00LogValue : QI := ⟨((57832799595 : Rat) / 137438953472), ((462662396785 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G021082F00LogValue_exact : logI q11EdgeS005G021082F00LogArgument = q11EdgeS005G021082F00LogValue := by
  refine q11LogI082_exact q11EdgeS005G021082F00LogArgument q11EdgeS005G021082F00LogK q11EdgeS005G021082F00LogPositive q11EdgeS005G021082F00LogValue q11EdgeS005G021082F00LogK_exact q11EdgeS005G021082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082F00LogArgument = N3.frac (1028839249836139151108608061943643020185878921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (675462408030653980970098047889188498025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 675462408030653980970098047889188498025000000 < (1028839249836139151108608061943643020185878921 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G021082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082F00LogPositive.lo = N3.frac (57832799595) (137438953472) := by simp only [q11EdgeS005G021082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G021082F00LogPositive.hi = N3.frac (462662396785) (1099511627776) := by simp only [q11EdgeS005G021082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G021082F00LogValue.lo = N3.frac (57832799595) (137438953472) := by simp only [q11EdgeS005G021082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G021082F00LogValue.hi = N3.frac (462662396785) (1099511627776) := by simp only [q11EdgeS005G021082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (57832799595 : Int) * 137438953472 = (57832799595 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G021082F00LogPositive.lo = q11EdgeS005G021082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (462662396785 : Int) * 1099511627776 = (462662396785 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G021082F00LogPositive.hi = q11EdgeS005G021082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G021082F00AtanMagnitude : Rat := ((21874182940911877961661 : Rat) / 23459739352850000000000)
def q11EdgeS005G021082F00AtanReduced : Rat := ((21874182940911877961661 : Rat) / 23459739352850000000000)
def q11EdgeS005G021082F00AtanRatio : Rat := ((17117513705097511846644 : Rat) / 159461506234135633884983)
def q11EdgeS005G021082F00AtanDown : Rat := ((118027891507 : Rat) / 1099511627776)
def q11EdgeS005G021082F00AtanUp : Rat := ((29506972877 : Rat) / 274877906944)
def q11EdgeS005G021082F00AtanIndex : Nat := 3
theorem q11EdgeS005G021082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G021082F00AtanArgument = q11EdgeS005G021082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G021082F00AtanArgument = N3.frac (21874182940911877961661) (23459739352850000000000) := by simp only [q11EdgeS005G021082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 23459739352850000000000 ≤ (21874182940911877961661 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G021082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G021082F00AtanMagnitude = N3.frac (21874182940911877961661) (23459739352850000000000) := by simp only [q11EdgeS005G021082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (21874182940911877961661 : Int) * 23459739352850000000000 = (21874182940911877961661 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G021082F00AtanArgument = q11EdgeS005G021082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G021082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G021082F00AtanMagnitude = q11EdgeS005G021082F00AtanReduced := by
  have hBridge1 : q11EdgeS005G021082F00AtanMagnitude = N3.frac (21874182940911877961661) (23459739352850000000000) := by simp only [q11EdgeS005G021082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (21874182940911877961661 : Int) * 1 ≤ (1 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G021082F00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G021082F00AtanReduced = N3.frac (21874182940911877961661) (23459739352850000000000) := by simp only [q11EdgeS005G021082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (21874182940911877961661 : Int) * 23459739352850000000000 = (21874182940911877961661 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G021082F00AtanMagnitude = q11EdgeS005G021082F00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G021082F00AtanIndex_exact : atIdx q11EdgeS005G021082F00AtanReduced = q11EdgeS005G021082F00AtanIndex := by
  have hBridge1 : q11EdgeS005G021082F00AtanReduced = N3.frac (21874182940911877961661) (23459739352850000000000) := by simp only [q11EdgeS005G021082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 23459739352850000000000 ≤ (21874182940911877961661 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G021082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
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
  have hInt24 : (3 : Int) * 23459739352850000000000 ≤ (21874182940911877961661 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G021082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 23459739352850000000000 ≤ (21874182940911877961661 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G021082F00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G021082F00AtanIndex]
theorem q11EdgeS005G021082F00AtanRatio_exact : (q11EdgeS005G021082F00AtanReduced - (q11EdgeS005G021082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G021082F00AtanReduced * ((q11EdgeS005G021082F00AtanIndex : Rat) / 4)) = q11EdgeS005G021082F00AtanRatio := by
  have hBridge1 : q11EdgeS005G021082F00AtanReduced = N3.frac (21874182940911877961661) (23459739352850000000000) := by simp only [q11EdgeS005G021082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G021082F00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G021082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G021082F00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G021082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((21874182940911877961661 : Int) * 4 - (3 : Int) * 23459739352850000000000) * (23459739352850000000000 : Int) = (4279378426274377961661 : Int) * 23459739352850000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G021082F00AtanReduced - ((q11EdgeS005G021082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (4279378426274377961661) (23459739352850000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (93838957411400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (21874182940911877961661 : Int) * (3 : Int) * (93838957411400000000000 : Int) = (65622548822735633884983 : Int) * 23459739352850000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082F00AtanReduced * ((q11EdgeS005G021082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (65622548822735633884983) (93838957411400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (93838957411400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (93838957411400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 93838957411400000000000 + (65622548822735633884983 : Int) * 1) * (93838957411400000000000 : Int) = (159461506234135633884983 : Int) * 1 * 93838957411400000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G021082F00AtanReduced * ((q11EdgeS005G021082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (159461506234135633884983) (93838957411400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (93838957411400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (159461506234135633884983 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (159461506234135633884983 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (4279378426274377961661 : Int) * 93838957411400000000000 * (159461506234135633884983 : Int) = (17117513705097511846644 : Int) * 23459739352850000000000 * (159461506234135633884983 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G021082F00AtanReduced - ((q11EdgeS005G021082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G021082F00AtanReduced * ((q11EdgeS005G021082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (17117513705097511846644) (159461506234135633884983) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G021082F00AtanRatio = N3.frac (17117513705097511846644) (159461506234135633884983) := by simp only [q11EdgeS005G021082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (159461506234135633884983 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (159461506234135633884983 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (17117513705097511846644 : Int) * 159461506234135633884983 = (17117513705097511846644 : Int) * 159461506234135633884983 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G021082F00AtanReduced - ((q11EdgeS005G021082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G021082F00AtanReduced * ((q11EdgeS005G021082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G021082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G021082F00AtanDown_exact : rdn q11EdgeS005G021082F00AtanRatio = q11EdgeS005G021082F00AtanDown := by
  have hBridge1 : q11EdgeS005G021082F00AtanRatio = N3.frac (17117513705097511846644) (159461506234135633884983) := by simp only [q11EdgeS005G021082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (159461506234135633884983 : Nat) := by decide +kernel
  have hInt3 : (118027891507 : Int) * 159461506234135633884983 ≤ (17117513705097511846644 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (17117513705097511846644 : Int) * 1099511627776 < ((118027891507 : Int)+1) * 159461506234135633884983 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G021082F00AtanRatio) = N3.frac (118027891507) 1099511627776 := root129_rdn_cert (118027891507 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G021082F00AtanDown = N3.frac (118027891507) (1099511627776) := by simp only [q11EdgeS005G021082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (118027891507 : Int) * 1099511627776 = (118027891507 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G021082F00AtanRatio) = q11EdgeS005G021082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G021082F00AtanUp_exact : rup q11EdgeS005G021082F00AtanRatio = q11EdgeS005G021082F00AtanUp := by
  have hBridge1 : q11EdgeS005G021082F00AtanRatio = N3.frac (17117513705097511846644) (159461506234135633884983) := by simp only [q11EdgeS005G021082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (159461506234135633884983 : Nat) := by decide +kernel
  have hInt3 : ((118027891508 : Int)-1) * 159461506234135633884983 < (17117513705097511846644 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (17117513705097511846644 : Int) * 1099511627776 ≤ (118027891508 : Int) * 159461506234135633884983 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G021082F00AtanRatio) = N3.frac (118027891508) 1099511627776 := root129_rup_cert (118027891508 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G021082F00AtanUp = N3.frac (29506972877) (274877906944) := by simp only [q11EdgeS005G021082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (118027891508 : Int) * 274877906944 = (29506972877 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G021082F00AtanRatio) = q11EdgeS005G021082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G021082F00AtanH0 : Rat := ((8913363847965859748379880340716757750956105985680827090128461683756051885069455924058612088581673444204046954378325794783533 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G021082F00AtanH1 : Rat := ((2450147217812920020443040369311982288953172843616298289969506596019074764146861805505428910873010843 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G021082F00AtanH2 : Rat := ((1214436500246926054122836952318475809221996967812268434945612902243393429213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G021082F00AtanH3 : Rat := ((143404127738630766097877445365538806376112647185839 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G021082F00AtanH4 : Rat := ((13172808767198627457188495 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G021082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G021082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G021082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G021082F00AtanP1 : Rat := ((13930583173588162731049 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G021082F00AtanP2 : Rat := ((194061147556257647617619783475149018308640401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G021082F00AtanP3 : Rat := ((2703384956794412391291769164383485898419450577309233614046218510649 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G021082F00AtanP4 : Rat := ((37659728990851603557816795715246193352323461194538308845450506580970656995811333129440801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G021082F00AtanP5 : Rat := ((524621987001847668516414066892433692206062991379257520312125908194389600362028337847673664757199006342330130249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G021082F00AtanP6 : Rat := ((7308290224622326951587399378675920545331617129207989548379557531026758144884228307098416057767497401579693019111511661698611726401201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G021082F00AtanH6_exact : hsum (-q11EdgeS005G021082F00AtanDown ^ 2) 6 0 = q11EdgeS005G021082F00AtanH6 := by
  have hBridge1 : q11EdgeS005G021082F00AtanDown = N3.frac (118027891507) (1099511627776) := by simp only [q11EdgeS005G021082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118027891507 : Int) * (118027891507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13930583173588162731049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082F00AtanDown * q11EdgeS005G021082F00AtanDown) = N3.frac (13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F00AtanDown ^ 2) = (q11EdgeS005G021082F00AtanDown * q11EdgeS005G021082F00AtanDown) := pow_two q11EdgeS005G021082F00AtanDown
  have hBridge8 : (q11EdgeS005G021082F00AtanDown ^ 2) = N3.frac (13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082F00AtanDown ^ 2)) = N3.frac (-13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G021082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G021082F00AtanH5_exact : hsum (-q11EdgeS005G021082F00AtanDown ^ 2) 5 1 = q11EdgeS005G021082F00AtanH5 := by
  have hBridge1 : q11EdgeS005G021082F00AtanDown = N3.frac (118027891507) (1099511627776) := by simp only [q11EdgeS005G021082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118027891507 : Int) * (118027891507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13930583173588162731049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082F00AtanDown * q11EdgeS005G021082F00AtanDown) = N3.frac (13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F00AtanDown ^ 2) = (q11EdgeS005G021082F00AtanDown * q11EdgeS005G021082F00AtanDown) := pow_two q11EdgeS005G021082F00AtanDown
  have hBridge8 : (q11EdgeS005G021082F00AtanDown ^ 2) = N3.frac (13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082F00AtanDown ^ 2)) = N3.frac (-13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-13930583173588162731049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G021082F00AtanDown ^ 2)) * q11EdgeS005G021082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G021082F00AtanDown ^ 2)) * q11EdgeS005G021082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G021082F00AtanDown ^ 2)) * q11EdgeS005G021082F00AtanH6)) = q11EdgeS005G021082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082F00AtanDown ^ 2) 5 0 q11EdgeS005G021082F00AtanH6 q11EdgeS005G021082F00AtanH5 q11EdgeS005G021082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f50ac8db0bb34c6a : q11EdgeS005G021082F00AtanH4 = N3.frac (13172808767198627457188495) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G021082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F00AtanH4_exact : hsum (-q11EdgeS005G021082F00AtanDown ^ 2) 4 2 = q11EdgeS005G021082F00AtanH4 := by
  have hBridge1 : q11EdgeS005G021082F00AtanDown = N3.frac (118027891507) (1099511627776) := by simp only [q11EdgeS005G021082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118027891507 : Int) * (118027891507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13930583173588162731049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082F00AtanDown * q11EdgeS005G021082F00AtanDown) = N3.frac (13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F00AtanDown ^ 2) = (q11EdgeS005G021082F00AtanDown * q11EdgeS005G021082F00AtanDown) := pow_two q11EdgeS005G021082F00AtanDown
  have hBridge8 : (q11EdgeS005G021082F00AtanDown ^ 2) = N3.frac (13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082F00AtanDown ^ 2)) = N3.frac (-13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082F00AtanH4 = N3.frac (13172808767198627457188495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f50ac8db0bb34c6a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13930583173588162731049 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13930583173588162731049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G021082F00AtanDown ^ 2)) * q11EdgeS005G021082F00AtanH5) = N3.frac (-13930583173588162731049) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13930583173588162731049 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13172808767198627457188495 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G021082F00AtanDown ^ 2)) * q11EdgeS005G021082F00AtanH5)) = N3.frac (13172808767198627457188495) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13172808767198627457188495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13172808767198627457188495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G021082F00AtanDown ^ 2)) * q11EdgeS005G021082F00AtanH5)) = q11EdgeS005G021082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082F00AtanDown ^ 2) 4 1 q11EdgeS005G021082F00AtanH5 q11EdgeS005G021082F00AtanH4 q11EdgeS005G021082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_314ae15da2ba51a7 : q11EdgeS005G021082F00AtanH3 = N3.frac (143404127738630766097877445365538806376112647185839) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G021082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F00AtanH3_exact : hsum (-q11EdgeS005G021082F00AtanDown ^ 2) 3 3 = q11EdgeS005G021082F00AtanH3 := by
  have hBridge1 : q11EdgeS005G021082F00AtanDown = N3.frac (118027891507) (1099511627776) := by simp only [q11EdgeS005G021082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118027891507 : Int) * (118027891507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13930583173588162731049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082F00AtanDown * q11EdgeS005G021082F00AtanDown) = N3.frac (13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F00AtanDown ^ 2) = (q11EdgeS005G021082F00AtanDown * q11EdgeS005G021082F00AtanDown) := pow_two q11EdgeS005G021082F00AtanDown
  have hBridge8 : (q11EdgeS005G021082F00AtanDown ^ 2) = N3.frac (13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082F00AtanDown ^ 2)) = N3.frac (-13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082F00AtanH3 = N3.frac (143404127738630766097877445365538806376112647185839) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_314ae15da2ba51a7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082F00AtanH4 = N3.frac (13172808767198627457188495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f50ac8db0bb34c6a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13930583173588162731049 : Int) * (13172808767198627457188495 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-183504908161231829183907581910458938546382081255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082F00AtanDown ^ 2)) * q11EdgeS005G021082F00AtanH4) = N3.frac (-183504908161231829183907581910458938546382081255) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-183504908161231829183907581910458938546382081255 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143404127738630766097877445365538806376112647185839 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G021082F00AtanDown ^ 2)) * q11EdgeS005G021082F00AtanH4)) = N3.frac (143404127738630766097877445365538806376112647185839) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143404127738630766097877445365538806376112647185839 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143404127738630766097877445365538806376112647185839 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G021082F00AtanDown ^ 2)) * q11EdgeS005G021082F00AtanH4)) = q11EdgeS005G021082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082F00AtanDown ^ 2) 3 2 q11EdgeS005G021082F00AtanH4 q11EdgeS005G021082F00AtanH3 q11EdgeS005G021082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0490f43f9c137cc0 : q11EdgeS005G021082F00AtanH2 = N3.frac (1214436500246926054122836952318475809221996967812268434945612902243393429213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G021082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F00AtanH2_exact : hsum (-q11EdgeS005G021082F00AtanDown ^ 2) 2 4 = q11EdgeS005G021082F00AtanH2 := by
  have hBridge1 : q11EdgeS005G021082F00AtanDown = N3.frac (118027891507) (1099511627776) := by simp only [q11EdgeS005G021082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118027891507 : Int) * (118027891507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13930583173588162731049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082F00AtanDown * q11EdgeS005G021082F00AtanDown) = N3.frac (13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F00AtanDown ^ 2) = (q11EdgeS005G021082F00AtanDown * q11EdgeS005G021082F00AtanDown) := pow_two q11EdgeS005G021082F00AtanDown
  have hBridge8 : (q11EdgeS005G021082F00AtanDown ^ 2) = N3.frac (13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082F00AtanDown ^ 2)) = N3.frac (-13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082F00AtanH2 = N3.frac (1214436500246926054122836952318475809221996967812268434945612902243393429213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0490f43f9c137cc0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082F00AtanH3 = N3.frac (143404127738630766097877445365538806376112647185839) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_314ae15da2ba51a7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13930583173588162731049 : Int) * (143404127738630766097877445365538806376112647185839 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1997703128898857255677643139273344449289874544507100606532039050478415111 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082F00AtanDown ^ 2)) * q11EdgeS005G021082F00AtanH3) = N3.frac (-1997703128898857255677643139273344449289874544507100606532039050478415111) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1997703128898857255677643139273344449289874544507100606532039050478415111 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1214436500246926054122836952318475809221996967812268434945612902243393429213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G021082F00AtanDown ^ 2)) * q11EdgeS005G021082F00AtanH3)) = N3.frac (1214436500246926054122836952318475809221996967812268434945612902243393429213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1214436500246926054122836952318475809221996967812268434945612902243393429213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1214436500246926054122836952318475809221996967812268434945612902243393429213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G021082F00AtanDown ^ 2)) * q11EdgeS005G021082F00AtanH3)) = q11EdgeS005G021082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082F00AtanDown ^ 2) 2 3 q11EdgeS005G021082F00AtanH3 q11EdgeS005G021082F00AtanH2 q11EdgeS005G021082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9181c7fae9d16ecb : q11EdgeS005G021082F00AtanH1 = N3.frac (2450147217812920020443040369311982288953172843616298289969506596019074764146861805505428910873010843) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G021082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F00AtanH1_exact : hsum (-q11EdgeS005G021082F00AtanDown ^ 2) 1 5 = q11EdgeS005G021082F00AtanH1 := by
  have hBridge1 : q11EdgeS005G021082F00AtanDown = N3.frac (118027891507) (1099511627776) := by simp only [q11EdgeS005G021082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118027891507 : Int) * (118027891507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13930583173588162731049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082F00AtanDown * q11EdgeS005G021082F00AtanDown) = N3.frac (13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F00AtanDown ^ 2) = (q11EdgeS005G021082F00AtanDown * q11EdgeS005G021082F00AtanDown) := pow_two q11EdgeS005G021082F00AtanDown
  have hBridge8 : (q11EdgeS005G021082F00AtanDown ^ 2) = N3.frac (13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082F00AtanDown ^ 2)) = N3.frac (-13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082F00AtanH1 = N3.frac (2450147217812920020443040369311982288953172843616298289969506596019074764146861805505428910873010843) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9181c7fae9d16ecb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082F00AtanH2 = N3.frac (1214436500246926054122836952318475809221996967812268434945612902243393429213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0490f43f9c137cc0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13930583173588162731049 : Int) * (1214436500246926054122836952318475809221996967812268434945612902243393429213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-16917808675731124723209701313850403412950879705635659319326461015589019129778029771092299538734437 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082F00AtanDown ^ 2)) * q11EdgeS005G021082F00AtanH2) = N3.frac (-16917808675731124723209701313850403412950879705635659319326461015589019129778029771092299538734437) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-16917808675731124723209701313850403412950879705635659319326461015589019129778029771092299538734437 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2450147217812920020443040369311982288953172843616298289969506596019074764146861805505428910873010843 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G021082F00AtanDown ^ 2)) * q11EdgeS005G021082F00AtanH2)) = N3.frac (2450147217812920020443040369311982288953172843616298289969506596019074764146861805505428910873010843) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2450147217812920020443040369311982288953172843616298289969506596019074764146861805505428910873010843 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2450147217812920020443040369311982288953172843616298289969506596019074764146861805505428910873010843 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G021082F00AtanDown ^ 2)) * q11EdgeS005G021082F00AtanH2)) = q11EdgeS005G021082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082F00AtanDown ^ 2) 1 4 q11EdgeS005G021082F00AtanH2 q11EdgeS005G021082F00AtanH1 q11EdgeS005G021082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_233e999d53c1e97a : q11EdgeS005G021082F00AtanH0 = N3.frac (8913363847965859748379880340716757750956105985680827090128461683756051885069455924058612088581673444204046954378325794783533) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G021082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F00AtanH0_exact : hsum (-q11EdgeS005G021082F00AtanDown ^ 2) 0 6 = q11EdgeS005G021082F00AtanH0 := by
  have hBridge1 : q11EdgeS005G021082F00AtanDown = N3.frac (118027891507) (1099511627776) := by simp only [q11EdgeS005G021082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118027891507 : Int) * (118027891507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13930583173588162731049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082F00AtanDown * q11EdgeS005G021082F00AtanDown) = N3.frac (13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F00AtanDown ^ 2) = (q11EdgeS005G021082F00AtanDown * q11EdgeS005G021082F00AtanDown) := pow_two q11EdgeS005G021082F00AtanDown
  have hBridge8 : (q11EdgeS005G021082F00AtanDown ^ 2) = N3.frac (13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082F00AtanDown ^ 2)) = N3.frac (-13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082F00AtanH0 = N3.frac (8913363847965859748379880340716757750956105985680827090128461683756051885069455924058612088581673444204046954378325794783533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_233e999d53c1e97a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082F00AtanH1 = N3.frac (2450147217812920020443040369311982288953172843616298289969506596019074764146861805505428910873010843) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9181c7fae9d16ecb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13930583173588162731049 : Int) * (2450147217812920020443040369311982288953172843616298289969506596019074764146861805505428910873010843 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-34131979605278514777879590273678393596324586472432381829772986657292125218898815333109060534004141721357536507244269764307 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082F00AtanDown ^ 2)) * q11EdgeS005G021082F00AtanH1) = N3.frac (-34131979605278514777879590273678393596324586472432381829772986657292125218898815333109060534004141721357536507244269764307) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-34131979605278514777879590273678393596324586472432381829772986657292125218898815333109060534004141721357536507244269764307 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8913363847965859748379880340716757750956105985680827090128461683756051885069455924058612088581673444204046954378325794783533 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G021082F00AtanDown ^ 2)) * q11EdgeS005G021082F00AtanH1)) = N3.frac (8913363847965859748379880340716757750956105985680827090128461683756051885069455924058612088581673444204046954378325794783533) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8913363847965859748379880340716757750956105985680827090128461683756051885069455924058612088581673444204046954378325794783533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8913363847965859748379880340716757750956105985680827090128461683756051885069455924058612088581673444204046954378325794783533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G021082F00AtanDown ^ 2)) * q11EdgeS005G021082F00AtanH1)) = q11EdgeS005G021082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082F00AtanDown ^ 2) 0 5 q11EdgeS005G021082F00AtanH1 q11EdgeS005G021082F00AtanH0 q11EdgeS005G021082F00AtanH1_exact hBridge33
theorem q11EdgeS005G021082F00AtanP0_exact : (q11EdgeS005G021082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G021082F00AtanP0 := by
  have hBridge1 : q11EdgeS005G021082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G021082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_28ba611a61c525bc : q11EdgeS005G021082F00AtanP1 = N3.frac (13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G021082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F00AtanP1_exact : (q11EdgeS005G021082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G021082F00AtanP1 := by
  have hBridge1 : q11EdgeS005G021082F00AtanP1 = N3.frac (13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_28ba611a61c525bc
  have hBridge2 : q11EdgeS005G021082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082F00AtanDown = N3.frac (118027891507) (1099511627776) := by simp only [q11EdgeS005G021082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118027891507 : Int) * (118027891507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13930583173588162731049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082F00AtanDown * q11EdgeS005G021082F00AtanDown) = N3.frac (13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F00AtanDown ^ 2) = (q11EdgeS005G021082F00AtanDown * q11EdgeS005G021082F00AtanDown) := pow_two q11EdgeS005G021082F00AtanDown
  have hBridge10 : (q11EdgeS005G021082F00AtanDown ^ 2) = N3.frac (13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13930583173588162731049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13930583173588162731049 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082F00AtanP0 * (q11EdgeS005G021082F00AtanDown ^ 2)) = N3.frac (13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13930583173588162731049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13930583173588162731049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082F00AtanP0 * (q11EdgeS005G021082F00AtanDown ^ 2)) = q11EdgeS005G021082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F00AtanDown ^ 2) 0 q11EdgeS005G021082F00AtanP0 q11EdgeS005G021082F00AtanP1 q11EdgeS005G021082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3d5c87cf3cb9e322 : q11EdgeS005G021082F00AtanP2 = N3.frac (194061147556257647617619783475149018308640401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G021082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F00AtanP2_exact : (q11EdgeS005G021082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G021082F00AtanP2 := by
  have hBridge1 : q11EdgeS005G021082F00AtanP2 = N3.frac (194061147556257647617619783475149018308640401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3d5c87cf3cb9e322
  have hBridge2 : q11EdgeS005G021082F00AtanP1 = N3.frac (13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_28ba611a61c525bc
  have hBridge3 : q11EdgeS005G021082F00AtanDown = N3.frac (118027891507) (1099511627776) := by simp only [q11EdgeS005G021082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118027891507 : Int) * (118027891507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13930583173588162731049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082F00AtanDown * q11EdgeS005G021082F00AtanDown) = N3.frac (13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F00AtanDown ^ 2) = (q11EdgeS005G021082F00AtanDown * q11EdgeS005G021082F00AtanDown) := pow_two q11EdgeS005G021082F00AtanDown
  have hBridge10 : (q11EdgeS005G021082F00AtanDown ^ 2) = N3.frac (13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13930583173588162731049 : Int) * (13930583173588162731049 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (194061147556257647617619783475149018308640401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082F00AtanP1 * (q11EdgeS005G021082F00AtanDown ^ 2)) = N3.frac (194061147556257647617619783475149018308640401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (194061147556257647617619783475149018308640401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (194061147556257647617619783475149018308640401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082F00AtanP1 * (q11EdgeS005G021082F00AtanDown ^ 2)) = q11EdgeS005G021082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F00AtanDown ^ 2) 1 q11EdgeS005G021082F00AtanP1 q11EdgeS005G021082F00AtanP2 q11EdgeS005G021082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_05cba965dc18fdff : q11EdgeS005G021082F00AtanP3 = N3.frac (2703384956794412391291769164383485898419450577309233614046218510649) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G021082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F00AtanP3_exact : (q11EdgeS005G021082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G021082F00AtanP3 := by
  have hBridge1 : q11EdgeS005G021082F00AtanP3 = N3.frac (2703384956794412391291769164383485898419450577309233614046218510649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_05cba965dc18fdff
  have hBridge2 : q11EdgeS005G021082F00AtanP2 = N3.frac (194061147556257647617619783475149018308640401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3d5c87cf3cb9e322
  have hBridge3 : q11EdgeS005G021082F00AtanDown = N3.frac (118027891507) (1099511627776) := by simp only [q11EdgeS005G021082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118027891507 : Int) * (118027891507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13930583173588162731049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082F00AtanDown * q11EdgeS005G021082F00AtanDown) = N3.frac (13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F00AtanDown ^ 2) = (q11EdgeS005G021082F00AtanDown * q11EdgeS005G021082F00AtanDown) := pow_two q11EdgeS005G021082F00AtanDown
  have hBridge10 : (q11EdgeS005G021082F00AtanDown ^ 2) = N3.frac (13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (194061147556257647617619783475149018308640401 : Int) * (13930583173588162731049 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2703384956794412391291769164383485898419450577309233614046218510649 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082F00AtanP2 * (q11EdgeS005G021082F00AtanDown ^ 2)) = N3.frac (2703384956794412391291769164383485898419450577309233614046218510649) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2703384956794412391291769164383485898419450577309233614046218510649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2703384956794412391291769164383485898419450577309233614046218510649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082F00AtanP2 * (q11EdgeS005G021082F00AtanDown ^ 2)) = q11EdgeS005G021082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F00AtanDown ^ 2) 2 q11EdgeS005G021082F00AtanP2 q11EdgeS005G021082F00AtanP3 q11EdgeS005G021082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ec551e3c97436ba1 : q11EdgeS005G021082F00AtanP4 = N3.frac (37659728990851603557816795715246193352323461194538308845450506580970656995811333129440801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G021082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F00AtanP4_exact : (q11EdgeS005G021082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G021082F00AtanP4 := by
  have hBridge1 : q11EdgeS005G021082F00AtanP4 = N3.frac (37659728990851603557816795715246193352323461194538308845450506580970656995811333129440801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ec551e3c97436ba1
  have hBridge2 : q11EdgeS005G021082F00AtanP3 = N3.frac (2703384956794412391291769164383485898419450577309233614046218510649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_05cba965dc18fdff
  have hBridge3 : q11EdgeS005G021082F00AtanDown = N3.frac (118027891507) (1099511627776) := by simp only [q11EdgeS005G021082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118027891507 : Int) * (118027891507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13930583173588162731049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082F00AtanDown * q11EdgeS005G021082F00AtanDown) = N3.frac (13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F00AtanDown ^ 2) = (q11EdgeS005G021082F00AtanDown * q11EdgeS005G021082F00AtanDown) := pow_two q11EdgeS005G021082F00AtanDown
  have hBridge10 : (q11EdgeS005G021082F00AtanDown ^ 2) = N3.frac (13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2703384956794412391291769164383485898419450577309233614046218510649 : Int) * (13930583173588162731049 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (37659728990851603557816795715246193352323461194538308845450506580970656995811333129440801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082F00AtanP3 * (q11EdgeS005G021082F00AtanDown ^ 2)) = N3.frac (37659728990851603557816795715246193352323461194538308845450506580970656995811333129440801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37659728990851603557816795715246193352323461194538308845450506580970656995811333129440801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (37659728990851603557816795715246193352323461194538308845450506580970656995811333129440801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082F00AtanP3 * (q11EdgeS005G021082F00AtanDown ^ 2)) = q11EdgeS005G021082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F00AtanDown ^ 2) 3 q11EdgeS005G021082F00AtanP3 q11EdgeS005G021082F00AtanP4 q11EdgeS005G021082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d209a82e383380de : q11EdgeS005G021082F00AtanP5 = N3.frac (524621987001847668516414066892433692206062991379257520312125908194389600362028337847673664757199006342330130249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G021082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F00AtanP5_exact : (q11EdgeS005G021082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G021082F00AtanP5 := by
  have hBridge1 : q11EdgeS005G021082F00AtanP5 = N3.frac (524621987001847668516414066892433692206062991379257520312125908194389600362028337847673664757199006342330130249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d209a82e383380de
  have hBridge2 : q11EdgeS005G021082F00AtanP4 = N3.frac (37659728990851603557816795715246193352323461194538308845450506580970656995811333129440801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ec551e3c97436ba1
  have hBridge3 : q11EdgeS005G021082F00AtanDown = N3.frac (118027891507) (1099511627776) := by simp only [q11EdgeS005G021082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118027891507 : Int) * (118027891507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13930583173588162731049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082F00AtanDown * q11EdgeS005G021082F00AtanDown) = N3.frac (13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F00AtanDown ^ 2) = (q11EdgeS005G021082F00AtanDown * q11EdgeS005G021082F00AtanDown) := pow_two q11EdgeS005G021082F00AtanDown
  have hBridge10 : (q11EdgeS005G021082F00AtanDown ^ 2) = N3.frac (13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37659728990851603557816795715246193352323461194538308845450506580970656995811333129440801 : Int) * (13930583173588162731049 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (524621987001847668516414066892433692206062991379257520312125908194389600362028337847673664757199006342330130249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082F00AtanP4 * (q11EdgeS005G021082F00AtanDown ^ 2)) = N3.frac (524621987001847668516414066892433692206062991379257520312125908194389600362028337847673664757199006342330130249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (524621987001847668516414066892433692206062991379257520312125908194389600362028337847673664757199006342330130249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (524621987001847668516414066892433692206062991379257520312125908194389600362028337847673664757199006342330130249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082F00AtanP4 * (q11EdgeS005G021082F00AtanDown ^ 2)) = q11EdgeS005G021082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F00AtanDown ^ 2) 4 q11EdgeS005G021082F00AtanP4 q11EdgeS005G021082F00AtanP5 q11EdgeS005G021082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3b0f82287b305d01 : q11EdgeS005G021082F00AtanP6 = N3.frac (7308290224622326951587399378675920545331617129207989548379557531026758144884228307098416057767497401579693019111511661698611726401201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G021082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F00AtanP6_exact : (q11EdgeS005G021082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G021082F00AtanP6 := by
  have hBridge1 : q11EdgeS005G021082F00AtanP6 = N3.frac (7308290224622326951587399378675920545331617129207989548379557531026758144884228307098416057767497401579693019111511661698611726401201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3b0f82287b305d01
  have hBridge2 : q11EdgeS005G021082F00AtanP5 = N3.frac (524621987001847668516414066892433692206062991379257520312125908194389600362028337847673664757199006342330130249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d209a82e383380de
  have hBridge3 : q11EdgeS005G021082F00AtanDown = N3.frac (118027891507) (1099511627776) := by simp only [q11EdgeS005G021082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118027891507 : Int) * (118027891507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13930583173588162731049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082F00AtanDown * q11EdgeS005G021082F00AtanDown) = N3.frac (13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F00AtanDown ^ 2) = (q11EdgeS005G021082F00AtanDown * q11EdgeS005G021082F00AtanDown) := pow_two q11EdgeS005G021082F00AtanDown
  have hBridge10 : (q11EdgeS005G021082F00AtanDown ^ 2) = N3.frac (13930583173588162731049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (524621987001847668516414066892433692206062991379257520312125908194389600362028337847673664757199006342330130249 : Int) * (13930583173588162731049 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (7308290224622326951587399378675920545331617129207989548379557531026758144884228307098416057767497401579693019111511661698611726401201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082F00AtanP5 * (q11EdgeS005G021082F00AtanDown ^ 2)) = N3.frac (7308290224622326951587399378675920545331617129207989548379557531026758144884228307098416057767497401579693019111511661698611726401201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7308290224622326951587399378675920545331617129207989548379557531026758144884228307098416057767497401579693019111511661698611726401201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (7308290224622326951587399378675920545331617129207989548379557531026758144884228307098416057767497401579693019111511661698611726401201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082F00AtanP5 * (q11EdgeS005G021082F00AtanDown ^ 2)) = q11EdgeS005G021082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F00AtanDown ^ 2) 5 q11EdgeS005G021082F00AtanP5 q11EdgeS005G021082F00AtanP6 q11EdgeS005G021082F00AtanP5_exact hBridge19
def q11EdgeS005G021082F00AtanSeries : QI := ⟨((16533670915615762862559557726563779886039956070115392581554295961151577453755406436171069512762705041412399626884937233512829877069833820459510047832814556820773 : Rat) / (45045 * 2 ^ 520)), ((16533670915762359719862674007798222381789981106820741808896950338743416544145157134752909442420964246614968083503487385882446865715435456716964647154371122154203 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G021082F00AtanShifted : QI := ⟨((11065189853625309390310764775108001849890467924461505506026224663489008598698037908864270988857535723253003035898558559083595724921045800654883460608886627761446829808984857109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((11065189853639289956093095162846681178146665367226995075316252781063635205302884624966999482167160673055067817671682086856889520012571475845102927704860613761860600346569795051 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G021082F00AtanPositive : QI := ⟨((11065189853625309390310764775108001849890467924461505506026224663489008598698037908864270988857535723253003035898558559083595724921045800654883460608886627761446829808984857109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((11065189853639289956093095162846681178146665367226995075316252781063635205302884624966999482167160673055067817671682086856889520012571475845102927704860613761860600346569795051 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G021082F00AtanValue : QI := ⟨((825114602545 : Rat) / 1099511627776), ((825114602547 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5e042acc80a46f63 : q11EdgeS005G021082F00AtanSeries.lo = N3.frac (16533670915615762862559557726563779886039956070115392581554295961151577453755406436171069512762705041412399626884937233512829877069833820459510047832814556820773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4fdf180e5727b961 : q11EdgeS005G021082F00AtanSeries.hi = N3.frac (16533670915762359719862674007798222381789981106820741808896950338743416544145157134752909442420964246614968083503487385882446865715435456716964647154371122154203) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F00AtanSeries_exact : atser q11EdgeS005G021082F00AtanRatio = q11EdgeS005G021082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G021082F00AtanRatio q11EdgeS005G021082F00AtanDown q11EdgeS005G021082F00AtanUp q11EdgeS005G021082F00AtanH0 q11EdgeS005G021082F00AtanP6 q11EdgeS005G021082F00AtanSeries
    q11EdgeS005G021082F00AtanDown_exact q11EdgeS005G021082F00AtanUp_exact q11EdgeS005G021082F00AtanH0_exact q11EdgeS005G021082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082F00AtanDown = N3.frac (118027891507) (1099511627776) := by simp only [q11EdgeS005G021082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G021082F00AtanUp = N3.frac (29506972877) (274877906944) := by simp only [q11EdgeS005G021082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G021082F00AtanH0 = N3.frac (8913363847965859748379880340716757750956105985680827090128461683756051885069455924058612088581673444204046954378325794783533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_233e999d53c1e97a
  have hBridge7 : q11EdgeS005G021082F00AtanP6 = N3.frac (7308290224622326951587399378675920545331617129207989548379557531026758144884228307098416057767497401579693019111511661698611726401201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3b0f82287b305d01
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (118027891507 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G021082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (118027891507 : Int) * (8913363847965859748379880340716757750956105985680827090128461683756051885069455924058612088581673444204046954378325794783533 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1052025541210130537021758835875759678446648602797129955323708586303165836145640576964308298700116426781018271901698815539010379474154231 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G021082F00AtanDown * q11EdgeS005G021082F00AtanH0) = N3.frac (1052025541210130537021758835875759678446648602797129955323708586303165836145640576964308298700116426781018271901698815539010379474154231) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (118027891507 : Int) * (7308290224622326951587399378675920545331617129207989548379557531026758144884228307098416057767497401579693019111511661698611726401201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (862582085733392665491839615294640759437752381863023391253732343928690996638324285705630128437728827944552418074058775941729032176198919182499907 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G021082F00AtanDown * q11EdgeS005G021082F00AtanP6) = N3.frac (862582085733392665491839615294640759437752381863023391253732343928690996638324285705630128437728827944552418074058775941729032176198919182499907) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (862582085733392665491839615294640759437752381863023391253732343928690996638324285705630128437728827944552418074058775941729032176198919182499907 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (862582085733392665491839615294640759437752381863023391253732343928690996638324285705630128437728827944552418074058775941729032176198919182499907 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G021082F00AtanDown * q11EdgeS005G021082F00AtanP6) / (13 : Rat)) = N3.frac (862582085733392665491839615294640759437752381863023391253732343928690996638324285705630128437728827944552418074058775941729032176198919182499907) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1052025541210130537021758835875759678446648602797129955323708586303165836145640576964308298700116426781018271901698815539010379474154231 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (862582085733392665491839615294640759437752381863023391253732343928690996638324285705630128437728827944552418074058775941729032176198919182499907 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16533670915615762862559557726563779886039956070115392581554295961151577453755406436171069512762705041412399626884937233512829877069833820459510047832814556820773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G021082F00AtanDown * q11EdgeS005G021082F00AtanH0) - ((q11EdgeS005G021082F00AtanDown * q11EdgeS005G021082F00AtanP6) / (13 : Rat))) = N3.frac (16533670915615762862559557726563779886039956070115392581554295961151577453755406436171069512762705041412399626884937233512829877069833820459510047832814556820773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1052025541210130537021758835875759678446648602797129955323708586303165836145640576964308298700116426781018271901698815539010379474154231 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (862582085733392665491839615294640759437752381863023391253732343928690996638324285705630128437728827944552418074058775941729032176198919182499907 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16533670915621740556413690137735638334573947930578296205560606713252965818898832264777773100062645058202473087662592981770083104387110002652491106342749281176283 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G021082F00AtanDown * q11EdgeS005G021082F00AtanH0) + ((q11EdgeS005G021082F00AtanDown * q11EdgeS005G021082F00AtanP6) / (13 : Rat))) = N3.frac (16533670915621740556413690137735638334573947930578296205560606713252965818898832264777773100062645058202473087662592981770083104387110002652491106342749281176283) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((29506972877 : Int) * 1099511627776 - (118027891507 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G021082F00AtanUp - q11EdgeS005G021082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((16533670915621740556413690137735638334573947930578296205560606713252965818898832264777773100062645058202473087662592981770083104387110002652491106342749281176283 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16533670915762359719862674007798222381789981106820741808896950338743416544145157134752909442420964246614968083503487385882446865715435456716964647154371122154203 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G021082F00AtanDown * q11EdgeS005G021082F00AtanH0) + ((q11EdgeS005G021082F00AtanDown * q11EdgeS005G021082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G021082F00AtanUp - q11EdgeS005G021082F00AtanDown)) = N3.frac (16533670915762359719862674007798222381789981106820741808896950338743416544145157134752909442420964246614968083503487385882446865715435456716964647154371122154203) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G021082F00AtanSeries.lo = N3.frac (16533670915615762862559557726563779886039956070115392581554295961151577453755406436171069512762705041412399626884937233512829877069833820459510047832814556820773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e042acc80a46f63
  have hBridge52 : q11EdgeS005G021082F00AtanSeries.hi = N3.frac (16533670915762359719862674007798222381789981106820741808896950338743416544145157134752909442420964246614968083503487385882446865715435456716964647154371122154203) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4fdf180e5727b961
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (16533670915615762862559557726563779886039956070115392581554295961151577453755406436171069512762705041412399626884937233512829877069833820459510047832814556820773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16533670915615762862559557726563779886039956070115392581554295961151577453755406436171069512762705041412399626884937233512829877069833820459510047832814556820773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G021082F00AtanDown * q11EdgeS005G021082F00AtanH0) - ((q11EdgeS005G021082F00AtanDown * q11EdgeS005G021082F00AtanP6) / (13 : Rat))) = q11EdgeS005G021082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (16533670915762359719862674007798222381789981106820741808896950338743416544145157134752909442420964246614968083503487385882446865715435456716964647154371122154203 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16533670915762359719862674007798222381789981106820741808896950338743416544145157134752909442420964246614968083503487385882446865715435456716964647154371122154203 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G021082F00AtanDown * q11EdgeS005G021082F00AtanH0) + ((q11EdgeS005G021082F00AtanDown * q11EdgeS005G021082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G021082F00AtanUp - q11EdgeS005G021082F00AtanDown)) = q11EdgeS005G021082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0167eeb29713478e : q11EdgeS005G021082F00AtanShifted.lo = N3.frac (11065189853625309390310764775108001849890467924461505506026224663489008598698037908864270988857535723253003035898558559083595724921045800654883460608886627761446829808984857109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2eb31055106d3d26 : q11EdgeS005G021082F00AtanShifted.hi = N3.frac (11065189853639289956093095162846681178146665367226995075316252781063635205302884624966999482167160673055067817671682086856889520012571475845102927704860613761860600346569795051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F00AtanShifted_exact : atanS q11EdgeS005G021082F00AtanReduced = q11EdgeS005G021082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G021082F00AtanReduced q11EdgeS005G021082F00AtanRatio q11EdgeS005G021082F00AtanIndex q11EdgeS005G021082F00AtanSeries q11EdgeS005G021082F00AtanShifted
    q11EdgeS005G021082F00AtanIndex_exact q11EdgeS005G021082F00AtanRatio_exact q11EdgeS005G021082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G021082F00AtanSeries.lo = N3.frac (16533670915615762862559557726563779886039956070115392581554295961151577453755406436171069512762705041412399626884937233512829877069833820459510047832814556820773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e042acc80a46f63
  have hBridge9 : q11EdgeS005G021082F00AtanSeries.hi = N3.frac (16533670915762359719862674007798222381789981106820741808896950338743416544145157134752909442420964246614968083503487385882446865715435456716964647154371122154203) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4fdf180e5727b961
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (16533670915615762862559557726563779886039956070115392581554295961151577453755406436171069512762705041412399626884937233512829877069833820459510047832814556820773 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11065189853625309390310764775108001849890467924461505506026224663489008598698037908864270988857535723253003035898558559083595724921045800654883460608886627761446829808984857109 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G021082F00AtanSeries.lo) = N3.frac (11065189853625309390310764775108001849890467924461505506026224663489008598698037908864270988857535723253003035898558559083595724921045800654883460608886627761446829808984857109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (16533670915762359719862674007798222381789981106820741808896950338743416544145157134752909442420964246614968083503487385882446865715435456716964647154371122154203 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11065189853639289956093095162846681178146665367226995075316252781063635205302884624966999482167160673055067817671682086856889520012571475845102927704860613761860600346569795051 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G021082F00AtanSeries.hi) = N3.frac (11065189853639289956093095162846681178146665367226995075316252781063635205302884624966999482167160673055067817671682086856889520012571475845102927704860613761860600346569795051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G021082F00AtanShifted.lo = N3.frac (11065189853625309390310764775108001849890467924461505506026224663489008598698037908864270988857535723253003035898558559083595724921045800654883460608886627761446829808984857109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0167eeb29713478e
  have hBridge21 : q11EdgeS005G021082F00AtanShifted.hi = N3.frac (11065189853639289956093095162846681178146665367226995075316252781063635205302884624966999482167160673055067817671682086856889520012571475845102927704860613761860600346569795051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2eb31055106d3d26
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (11065189853625309390310764775108001849890467924461505506026224663489008598698037908864270988857535723253003035898558559083595724921045800654883460608886627761446829808984857109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11065189853625309390310764775108001849890467924461505506026224663489008598698037908864270988857535723253003035898558559083595724921045800654883460608886627761446829808984857109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G021082F00AtanSeries.lo) = q11EdgeS005G021082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (11065189853639289956093095162846681178146665367226995075316252781063635205302884624966999482167160673055067817671682086856889520012571475845102927704860613761860600346569795051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11065189853639289956093095162846681178146665367226995075316252781063635205302884624966999482167160673055067817671682086856889520012571475845102927704860613761860600346569795051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G021082F00AtanSeries.hi) = q11EdgeS005G021082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G021082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1b3bacc5102c0b6b : q11EdgeS005G021082F00AtanPositive.lo = N3.frac (11065189853625309390310764775108001849890467924461505506026224663489008598698037908864270988857535723253003035898558559083595724921045800654883460608886627761446829808984857109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2deaa1f45887ef6f : q11EdgeS005G021082F00AtanPositive.hi = N3.frac (11065189853639289956093095162846681178146665367226995075316252781063635205302884624966999482167160673055067817671682086856889520012571475845102927704860613761860600346569795051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F00AtanPositive_exact : atanP q11EdgeS005G021082F00AtanMagnitude = q11EdgeS005G021082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G021082F00AtanMagnitude q11EdgeS005G021082F00AtanReduced q11EdgeS005G021082F00AtanShifted q11EdgeS005G021082F00AtanPositive
    q11EdgeS005G021082F00AtanReduced_exact q11EdgeS005G021082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082F00AtanMagnitude = N3.frac (21874182940911877961661) (23459739352850000000000) := by simp only [q11EdgeS005G021082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (21874182940911877961661 : Int) * 1 ≤ (1 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G021082F00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082F00AtanShifted.lo = N3.frac (11065189853625309390310764775108001849890467924461505506026224663489008598698037908864270988857535723253003035898558559083595724921045800654883460608886627761446829808984857109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0167eeb29713478e
  have hBridge10 : q11EdgeS005G021082F00AtanShifted.hi = N3.frac (11065189853639289956093095162846681178146665367226995075316252781063635205302884624966999482167160673055067817671682086856889520012571475845102927704860613761860600346569795051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2eb31055106d3d26
  have hBridge11 : q11EdgeS005G021082F00AtanPositive.lo = N3.frac (11065189853625309390310764775108001849890467924461505506026224663489008598698037908864270988857535723253003035898558559083595724921045800654883460608886627761446829808984857109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1b3bacc5102c0b6b
  have hBridge12 : q11EdgeS005G021082F00AtanPositive.hi = N3.frac (11065189853639289956093095162846681178146665367226995075316252781063635205302884624966999482167160673055067817671682086856889520012571475845102927704860613761860600346569795051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2deaa1f45887ef6f
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (11065189853625309390310764775108001849890467924461505506026224663489008598698037908864270988857535723253003035898558559083595724921045800654883460608886627761446829808984857109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11065189853625309390310764775108001849890467924461505506026224663489008598698037908864270988857535723253003035898558559083595724921045800654883460608886627761446829808984857109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G021082F00AtanShifted.lo = q11EdgeS005G021082F00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (11065189853639289956093095162846681178146665367226995075316252781063635205302884624966999482167160673055067817671682086856889520012571475845102927704860613761860600346569795051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11065189853639289956093095162846681178146665367226995075316252781063635205302884624966999482167160673055067817671682086856889520012571475845102927704860613761860600346569795051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G021082F00AtanShifted.hi = q11EdgeS005G021082F00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G021082F00AtanValue_exact : atanI q11EdgeS005G021082F00AtanArgument = q11EdgeS005G021082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G021082F00AtanArgument q11EdgeS005G021082F00AtanMagnitude q11EdgeS005G021082F00AtanPositive q11EdgeS005G021082F00AtanValue
    q11EdgeS005G021082F00AtanMagnitude_exact q11EdgeS005G021082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082F00AtanArgument = N3.frac (21874182940911877961661) (23459739352850000000000) := by simp only [q11EdgeS005G021082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 23459739352850000000000 ≤ (21874182940911877961661 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G021082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082F00AtanPositive.lo = N3.frac (11065189853625309390310764775108001849890467924461505506026224663489008598698037908864270988857535723253003035898558559083595724921045800654883460608886627761446829808984857109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1b3bacc5102c0b6b
  have hBridge10 : q11EdgeS005G021082F00AtanPositive.hi = N3.frac (11065189853639289956093095162846681178146665367226995075316252781063635205302884624966999482167160673055067817671682086856889520012571475845102927704860613761860600346569795051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2deaa1f45887ef6f
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (825114602545 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (11065189853625309390310764775108001849890467924461505506026224663489008598698037908864270988857535723253003035898558559083595724921045800654883460608886627761446829808984857109 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13779008145592885331545660922321424922871539933848762884886573078335803997084245599192694694493008137135686692519954636694071093468464213035227557078626220151779390051355459584 rfl
  have hInt13 : (11065189853625309390310764775108001849890467924461505506026224663489008598698037908864270988857535723253003035898558559083595724921045800654883460608886627761446829808984857109 : Int) * 1099511627776 < ((825114602545 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 965979847675285721928752067038495458288324162552222459340912889253230688820610933278995436389027138750482376132639703166948038642476539973490795447717971848220609948644540415 rfl
  have hBridge14 : (rdn q11EdgeS005G021082F00AtanPositive.lo) = N3.frac (825114602545) 1099511627776 := root129_rdn_cert (825114602545 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((825114602547 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (11065189853639289956093095162846681178146665367226995075316252781063635205302884624966999482167160673055067817671682086856889520012571475845102927704860613761860600346569795051 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14405814792884245799255787860415386396843707205075733739945900494240974944258545580562658688541510074418783173805165638997045993053188161404138168018262681457545094519718936575 rfl
  have hInt17 : (11065189853639289956093095162846681178146665367226995075316252781063635205302884624966999482167160673055067817671682086856889520012571475845102927704860613761860600346569795051 : Int) * 1099511627776 ≤ (825114602547 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 339173200383925254218625128944533984316156891325251604281585473348059741646310951909031442340525201467385894847428700863973139057752591604580184508081510542454905480281063424 rfl
  have hBridge18 : (rup q11EdgeS005G021082F00AtanPositive.hi) = N3.frac (825114602547) 1099511627776 := root129_rup_cert (825114602547 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G021082F00AtanValue.lo = N3.frac (825114602545) (1099511627776) := by simp only [q11EdgeS005G021082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G021082F00AtanValue.hi = N3.frac (825114602547) (1099511627776) := by simp only [q11EdgeS005G021082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (825114602545 : Int) * 1099511627776 = (825114602545 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G021082F00AtanPositive.lo) = q11EdgeS005G021082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (825114602547 : Int) * 1099511627776 = (825114602547 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G021082F00AtanPositive.hi) = q11EdgeS005G021082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G021082F00 : EV := ⟨⟨((1761450413 : Rat) / 137438953472), ((14091603317 : Rat) / 1099511627776)⟩, ⟨((57832799595 : Rat) / 274877906944), ((462662396785 : Rat) / 2199023255552)⟩, ⟨((825114602545 : Rat) / 1099511627776), ((825114602547 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G021082F00AtU_exact : edge q11EdgeS005G021082F00U q11EdgeS005G021082Y = q11EdgeS005G021082F00 := by
  refine q11Edge082_exact q11EdgeS005G021082F00U q11EdgeS005G021082Y q11EdgeS005G021082F00LogArgument q11EdgeS005G021082F00AtanArgument q11EdgeS005G021082F00LogValue q11EdgeS005G021082F00AtanValue q11EdgeS005G021082F00
    q11EdgeS005G021082F00LogArgument_exact q11EdgeS005G021082F00AtanArgument_exact q11EdgeS005G021082F00LogValue_exact q11EdgeS005G021082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082F00U = N3.frac (21874182940911877961661) (25989659636683470445000) := by simp only [q11EdgeS005G021082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 25989659636683470445000 ≤ (21874182940911877961661 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G021082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (5197931927336694089 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 5197931927336694089 ≤ (4691947870570000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G021082F00LogValue.lo = N3.frac (57832799595) (137438953472) := by simp only [q11EdgeS005G021082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G021082F00LogValue.hi = N3.frac (462662396785) (1099511627776) := by simp only [q11EdgeS005G021082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (57832799595 : Int) * (274877906944 : Int) = (57832799595 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F00LogValue.lo) = N3.frac (57832799595) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (462662396785 : Int) * (2199023255552 : Int) = (462662396785 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F00LogValue.hi) = N3.frac (462662396785) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G021082F00AtanValue.lo = N3.frac (825114602545) (1099511627776) := by simp only [q11EdgeS005G021082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G021082F00AtanValue.hi = N3.frac (825114602547) (1099511627776) := by simp only [q11EdgeS005G021082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((57832799595 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-217045107349 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F00LogValue.lo) - (1 : Rat)) = N3.frac (-217045107349) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (7143983243118511837763684270080000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (21874182940911877961661 : Int) * (-217045107349 : Int) * (7143983243118511837763684270080000 : Int) = (-4747684384581883076137899051346689 : Int) * 25989659636683470445000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G021082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F00LogValue.lo) - (1 : Rat))) = N3.frac (-4747684384581883076137899051346689) (7143983243118511837763684270080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (4691947870570000000 : Int) * (825114602545 : Int) * (44649895269490698986023026688 : Int) = (30245271112400192598442578125 : Int) * 5197931927336694089 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G021082Y * q11EdgeS005G021082F00AtanValue.lo) = N3.frac (30245271112400192598442578125) (44649895269490698986023026688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (7143983243118511837763684270080000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (7143983243118511837763684270080000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-4747684384581883076137899051346689 : Int) * 44649895269490698986023026688 + (30245271112400192598442578125 : Int) * 7143983243118511837763684270080000) * (7143983243118511837763684270080000 : Int) = (91558993402147739612913448653311 : Int) * 7143983243118511837763684270080000 * 44649895269490698986023026688 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G021082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082F00AtanValue.lo)) = N3.frac (91558993402147739612913448653311) (7143983243118511837763684270080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((462662396785 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1736360858767 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F00LogValue.hi) - (1 : Rat)) = N3.frac (-1736360858767) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (57151865944948094702109474160640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (21874182940911877961661 : Int) * (-1736360858767 : Int) * (57151865944948094702109474160640000 : Int) = (-37981475076108210035580395461731987 : Int) * 25989659636683470445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G021082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F00LogValue.hi) - (1 : Rat))) = N3.frac (-37981475076108210035580395461731987) (57151865944948094702109474160640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (4691947870570000000 : Int) * (825114602547 : Int) * (44649895269490698986023026688 : Int) = (30245271112473504283920234375 : Int) * 5197931927336694089 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G021082Y * q11EdgeS005G021082F00AtanValue.hi) = N3.frac (30245271112473504283920234375) (44649895269490698986023026688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (57151865944948094702109474160640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (57151865944948094702109474160640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-37981475076108210035580395461731987 : Int) * 44649895269490698986023026688 + (30245271112473504283920234375 : Int) * 57151865944948094702109474160640000) * (57151865944948094702109474160640000 : Int) = (732471947857875447837504538268013 : Int) * 57151865944948094702109474160640000 * 44649895269490698986023026688 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G021082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082F00AtanValue.hi)) = N3.frac (732471947857875447837504538268013) (57151865944948094702109474160640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (7143983243118511837763684270080000 : Nat) := by decide +kernel
  have hInt79 : (14091603304 : Int) * 7143983243118511837763684270080000 ≤ (91558993402147739612913448653311 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (91558993402147739612913448653311 : Int) * 1099511627776 < ((14091603304 : Int)+1) * 7143983243118511837763684270080000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G021082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082F00AtanValue.lo))) = N3.frac (14091603304) 1099511627776 := root129_rdn_cert (14091603304 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (57151865944948094702109474160640000 : Nat) := by decide +kernel
  have hInt83 : ((14091603317 : Int)-1) * 57151865944948094702109474160640000 < (732471947857875447837504538268013 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (732471947857875447837504538268013 : Int) * 1099511627776 ≤ (14091603317 : Int) * 57151865944948094702109474160640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G021082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082F00AtanValue.hi))) = N3.frac (14091603317) 1099511627776 := root129_rup_cert (14091603317 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G021082F00.g.lo = N3.frac (1761450413) (137438953472) := by simp only [q11EdgeS005G021082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (14091603304 : Int) * 137438953472 = (1761450413 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G021082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082F00AtanValue.lo))) = q11EdgeS005G021082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G021082F00.g.hi = N3.frac (14091603317) (1099511627776) := by simp only [q11EdgeS005G021082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (14091603317 : Int) * 1099511627776 = (14091603317 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G021082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082F00AtanValue.hi))) = q11EdgeS005G021082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G021082F00.l.lo = N3.frac (57832799595) (274877906944) := by simp only [q11EdgeS005G021082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (57832799595 : Int) * 274877906944 = (57832799595 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F00LogValue.lo) = q11EdgeS005G021082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G021082F00.l.hi = N3.frac (462662396785) (2199023255552) := by simp only [q11EdgeS005G021082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (462662396785 : Int) * 2199023255552 = (462662396785 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F00LogValue.hi) = q11EdgeS005G021082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G021082F00.a.lo = N3.frac (825114602545) (1099511627776) := by simp only [q11EdgeS005G021082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (825114602545 : Int) * 1099511627776 = (825114602545 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G021082F00AtanValue.lo = q11EdgeS005G021082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G021082F00.a.hi = N3.frac (825114602547) (1099511627776) := by simp only [q11EdgeS005G021082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (825114602547 : Int) * 1099511627776 = (825114602547 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G021082F00AtanValue.hi = q11EdgeS005G021082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G021082F00_exact : edge (q11EdgeS005G021082X + frequencyEdge 0) q11EdgeS005G021082Y = q11EdgeS005G021082F00 := by
  rw [q11EdgeS005G021082F00U_exact]
  exact q11EdgeS005G021082F00AtU_exact

end Li2Lean.P0.Q11Data
end
