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

def q11EdgeS005G021082P05U : Rat := ((-6930799529763946950107 : Rat) / 12994829818341735222500)
def q11EdgeS005G021082P05LogArgument : Rat := ((185625824747690882366329404141783787147311449 : Rat) / 168865602007663495242524511972297124506250000)
def q11EdgeS005G021082P05AtanArgument : Rat := ((-6930799529763946950107 : Rat) / 11729869676425000000000)
theorem q11EdgeS005G021082P05U_exact : q11EdgeS005G021082X - pinnedEdge 5 = q11EdgeS005G021082P05U := by
  have hBridge1 : q11EdgeS005G021082X = N3.frac (8879353122570142739161) (25989659636683470445000) := by simp only [q11EdgeS005G021082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (12994829818341735222500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((8879353122570142739161 : Int) * 32 - (28 : Int) * 25989659636683470445000) * (12994829818341735222500 : Int) = (-6930799529763946950107 : Int) * 25989659636683470445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G021082X - pinnedEdge 5) = N3.frac (-6930799529763946950107) (12994829818341735222500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G021082P05U = N3.frac (-6930799529763946950107) (12994829818341735222500) := by simp only [q11EdgeS005G021082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (12994829818341735222500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (12994829818341735222500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-6930799529763946950107 : Int) * 12994829818341735222500 = (-6930799529763946950107 : Int) * 12994829818341735222500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G021082X - pinnedEdge 5) = q11EdgeS005G021082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G021082P05LogArgument_exact : q11EdgeS005G021082P05U ^ 2 + q11EdgeS005G021082Y ^ 2 = q11EdgeS005G021082P05LogArgument := by
  have hBridge1 : q11EdgeS005G021082P05U = N3.frac (-6930799529763946950107) (12994829818341735222500) := by simp only [q11EdgeS005G021082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (12994829818341735222500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (12994829818341735222500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (168865602007663495242524511972297124506250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-6930799529763946950107 : Int) * (-6930799529763946950107 : Int) * (168865602007663495242524511972297124506250000 : Int) = (48035982121776148165548779141783787147311449 : Int) * 12994829818341735222500 * 12994829818341735222500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P05U * q11EdgeS005G021082P05U) = N3.frac (48035982121776148165548779141783787147311449) (168865602007663495242524511972297124506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P05U ^ 2) = (q11EdgeS005G021082P05U * q11EdgeS005G021082P05U) := pow_two q11EdgeS005G021082P05U
  have hBridge8 : (q11EdgeS005G021082P05U ^ 2) = N3.frac (48035982121776148165548779141783787147311449) (168865602007663495242524511972297124506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082Y = N3.frac (4691947870570000000) (5197931927336694089) := by simp only [q11EdgeS005G021082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (27018496321226159238803921915567539921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4691947870570000000 : Int) * (4691947870570000000 : Int) * (27018496321226159238803921915567539921 : Int) = (22014374820146357472124900000000000000 : Int) * 5197931927336694089 * 5197931927336694089 := by decide +kernel
  have hBridge14 : (q11EdgeS005G021082Y * q11EdgeS005G021082Y) = N3.frac (22014374820146357472124900000000000000) (27018496321226159238803921915567539921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G021082Y ^ 2) = (q11EdgeS005G021082Y * q11EdgeS005G021082Y) := pow_two q11EdgeS005G021082Y
  have hBridge16 : (q11EdgeS005G021082Y ^ 2) = N3.frac (22014374820146357472124900000000000000) (27018496321226159238803921915567539921) := hBridge15.trans hBridge14
  have hInt17 : (168865602007663495242524511972297124506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27018496321226159238803921915567539921 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (168865602007663495242524511972297124506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((48035982121776148165548779141783787147311449 : Int) * 27018496321226159238803921915567539921 + (22014374820146357472124900000000000000 : Int) * 168865602007663495242524511972297124506250000) * (168865602007663495242524511972297124506250000 : Int) = (185625824747690882366329404141783787147311449 : Int) * 168865602007663495242524511972297124506250000 * 27018496321226159238803921915567539921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G021082P05U ^ 2) + (q11EdgeS005G021082Y ^ 2)) = N3.frac (185625824747690882366329404141783787147311449) (168865602007663495242524511972297124506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G021082P05LogArgument = N3.frac (185625824747690882366329404141783787147311449) (168865602007663495242524511972297124506250000) := by simp only [q11EdgeS005G021082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (168865602007663495242524511972297124506250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (168865602007663495242524511972297124506250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (185625824747690882366329404141783787147311449 : Int) * 168865602007663495242524511972297124506250000 = (185625824747690882366329404141783787147311449 : Int) * 168865602007663495242524511972297124506250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G021082P05U ^ 2) + (q11EdgeS005G021082Y ^ 2)) = q11EdgeS005G021082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G021082P05AtanArgument_exact : q11EdgeS005G021082P05U / q11EdgeS005G021082Y = q11EdgeS005G021082P05AtanArgument := by
  have hBridge1 : q11EdgeS005G021082P05U = N3.frac (-6930799529763946950107) (12994829818341735222500) := by simp only [q11EdgeS005G021082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082Y = N3.frac (4691947870570000000) (5197931927336694089) := by simp only [q11EdgeS005G021082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12994829818341735222500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11729869676425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4691947870570000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-6930799529763946950107 : Int) * 5197931927336694089 * (11729869676425000000000 : Int) = (-6930799529763946950107 : Int) * 12994829818341735222500 * (4691947870570000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P05U / q11EdgeS005G021082Y) = N3.frac (-6930799529763946950107) (11729869676425000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G021082P05AtanArgument = N3.frac (-6930799529763946950107) (11729869676425000000000) := by simp only [q11EdgeS005G021082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (11729869676425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (11729869676425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-6930799529763946950107 : Int) * 11729869676425000000000 = (-6930799529763946950107 : Int) * 11729869676425000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G021082P05U / q11EdgeS005G021082Y) = q11EdgeS005G021082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G021082P05LogK : Int := 0
def q11EdgeS005G021082P05LogDown : Rat := ((302160046657 : Rat) / 274877906944)
def q11EdgeS005G021082P05LogUp : Rat := ((1208640186629 : Rat) / 1099511627776)
def q11EdgeS005G021082P05LogY : Rat := ((27282139713 : Rat) / 577037953601)
theorem q11EdgeS005G021082P05LogK_exact : logRed q11EdgeS005G021082P05LogArgument = q11EdgeS005G021082P05LogK := by
  have hBridge1 : q11EdgeS005G021082P05LogArgument = N3.frac (185625824747690882366329404141783787147311449) (168865602007663495242524511972297124506250000) := by simp only [q11EdgeS005G021082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (168865602007663495242524511972297124506250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (18165288395688119621226175691195590759211049 : Int) * 185625824747690882366329404141783787147311449 + (-19968226803681660102688683390448300936209716 : Int) * 168865602007663495242524511972297124506250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G021082P05LogArgument.num = (185625824747690882366329404141783787147311449 : Int) ∧ q11EdgeS005G021082P05LogArgument.den = (168865602007663495242524511972297124506250000 : Nat) := N3.canonical hInt2 (18165288395688119621226175691195590759211049) (-19968226803681660102688683390448300936209716) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 185625824747690882366329404141783787147311449 := by decide +kernel
  have hInt6 : (185625824747690882366329404141783787147311449 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 185625824747690882366329404141783787147311449 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 146 ≤ 168865602007663495242524511972297124506250000 := by decide +kernel
  have hInt9 : (168865602007663495242524511972297124506250000 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 168865602007663495242524511972297124506250000 = 146 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (168865602007663495242524511972297124506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (337731204015326990485049023944594249012500000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (185625824747690882366329404141783787147311449 : Int) * 1 * (337731204015326990485049023944594249012500000 : Int) = (185625824747690882366329404141783787147311449 : Int) * 168865602007663495242524511972297124506250000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082P05LogArgument / pow2z (1 : Int)) = N3.frac (185625824747690882366329404141783787147311449) (337731204015326990485049023944594249012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (337731204015326990485049023944594249012500000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (185625824747690882366329404141783787147311449 : Int) * 3 ≤ (4 : Int) * 337731204015326990485049023944594249012500000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G021082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (337731204015326990485049023944594249012500000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (185625824747690882366329404141783787147311449 : Int) * 3 < (2 : Int) * 337731204015326990485049023944594249012500000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G021082P05LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 146 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G021082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G021082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 185625824747690882366329404141783787147311449 : Int) - (Nat.log2 168865602007663495242524511972297124506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G021082P05LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS005G021082P05LogDown_exact : rdn (q11EdgeS005G021082P05LogArgument / pow2z q11EdgeS005G021082P05LogK) = q11EdgeS005G021082P05LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G021082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G021082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G021082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P05LogArgument = N3.frac (185625824747690882366329404141783787147311449) (168865602007663495242524511972297124506250000) := by simp only [q11EdgeS005G021082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (168865602007663495242524511972297124506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (168865602007663495242524511972297124506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (185625824747690882366329404141783787147311449 : Int) * 1 * (168865602007663495242524511972297124506250000 : Int) = (185625824747690882366329404141783787147311449 : Int) * 168865602007663495242524511972297124506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P05LogArgument / pow2z q11EdgeS005G021082P05LogK) = N3.frac (185625824747690882366329404141783787147311449) (168865602007663495242524511972297124506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (168865602007663495242524511972297124506250000 : Nat) := by decide +kernel
  have hInt17 : (1208640186628 : Int) * 168865602007663495242524511972297124506250000 ≤ (185625824747690882366329404141783787147311449 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (185625824747690882366329404141783787147311449 : Int) * 1099511627776 < ((1208640186628 : Int)+1) * 168865602007663495242524511972297124506250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G021082P05LogArgument / pow2z q11EdgeS005G021082P05LogK)) = N3.frac (1208640186628) 1099511627776 := root129_rdn_cert (1208640186628 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G021082P05LogDown = N3.frac (302160046657) (274877906944) := by simp only [q11EdgeS005G021082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1208640186628 : Int) * 274877906944 = (302160046657 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G021082P05LogArgument / pow2z q11EdgeS005G021082P05LogK)) = q11EdgeS005G021082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G021082P05LogUp_exact : rup (q11EdgeS005G021082P05LogArgument / pow2z q11EdgeS005G021082P05LogK) = q11EdgeS005G021082P05LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G021082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G021082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G021082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P05LogArgument = N3.frac (185625824747690882366329404141783787147311449) (168865602007663495242524511972297124506250000) := by simp only [q11EdgeS005G021082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (168865602007663495242524511972297124506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (168865602007663495242524511972297124506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (185625824747690882366329404141783787147311449 : Int) * 1 * (168865602007663495242524511972297124506250000 : Int) = (185625824747690882366329404141783787147311449 : Int) * 168865602007663495242524511972297124506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P05LogArgument / pow2z q11EdgeS005G021082P05LogK) = N3.frac (185625824747690882366329404141783787147311449) (168865602007663495242524511972297124506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (168865602007663495242524511972297124506250000 : Nat) := by decide +kernel
  have hInt17 : ((1208640186629 : Int)-1) * 168865602007663495242524511972297124506250000 < (185625824747690882366329404141783787147311449 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (185625824747690882366329404141783787147311449 : Int) * 1099511627776 ≤ (1208640186629 : Int) * 168865602007663495242524511972297124506250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G021082P05LogArgument / pow2z q11EdgeS005G021082P05LogK)) = N3.frac (1208640186629) 1099511627776 := root129_rup_cert (1208640186629 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G021082P05LogUp = N3.frac (1208640186629) (1099511627776) := by simp only [q11EdgeS005G021082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1208640186629 : Int) * 1099511627776 = (1208640186629 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G021082P05LogArgument / pow2z q11EdgeS005G021082P05LogK)) = q11EdgeS005G021082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G021082P05LogY_exact : logCoordinate q11EdgeS005G021082P05LogDown = q11EdgeS005G021082P05LogY := by
  have hBridge1 : q11EdgeS005G021082P05LogDown = N3.frac (302160046657) (274877906944) := by simp only [q11EdgeS005G021082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((302160046657 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (27282139713 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G021082P05LogDown - (1 : Rat)) = N3.frac (27282139713) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((302160046657 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (577037953601 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G021082P05LogDown + (1 : Rat)) = N3.frac (577037953601) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (577037953601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (577037953601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27282139713 : Int) * 274877906944 * (577037953601 : Int) = (27282139713 : Int) * 274877906944 * (577037953601 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G021082P05LogDown - (1 : Rat)) / (q11EdgeS005G021082P05LogDown + (1 : Rat))) = N3.frac (27282139713) (577037953601) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G021082P05LogDown = ((q11EdgeS005G021082P05LogDown - (1 : Rat)) / (q11EdgeS005G021082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G021082P05LogDown = N3.frac (27282139713) (577037953601) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G021082P05LogY = N3.frac (27282139713) (577037953601) := by simp only [q11EdgeS005G021082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (577037953601 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (577037953601 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (27282139713 : Int) * 577037953601 = (27282139713 : Int) * 577037953601 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G021082P05LogDown = q11EdgeS005G021082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G021082P05LogH0 : Rat := ((1576988170141252616281343240785081063356354406155884759440645129116947530159910683704230274085164221309986710721643257612 : Rat) / 1575812421764516236673624560640147905995967180006331312222509409080047820391801327530878921155554956354876345283353360385)
def q11EdgeS005G021082P05LogH1 : Rat := ((4738913540737519006450524696695025394504489721734478967349668049537897415935391136829137543692449 : Rat) / 14197667998015701827480292606714630823976050995362837797421646081050839167594280278924831497665155)
def q11EdgeS005G021082P05LogH2 : Rat := ((2847154829441010416749536796775743557045166493157773779298207400450323552 : Rat) / 14213040827407822990255704532357473925486804232881455802518442722216816385)
def q11EdgeS005G021082P05LogH3 : Rat := ((1221703998855533101518236468380990201156981143095 : Rat) / 8537058181236317195052997079825730308106805228877)
def q11EdgeS005G021082P05LogH4 : Rat := ((3669399635182204983040532 : Rat) / 32964307189706953057852899)
def q11EdgeS005G021082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G021082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G021082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G021082P05LogP1 : Rat := ((744315147319651722369 : Rat) / 332972799896029828867201)
def q11EdgeS005G021082P05LogP2 : Rat := ((554005038529474846549948070099468254972161 : Rat) / 110870885470601522013675286750983510494893574401)
def q11EdgeS005G021082P05LogP3 : Rat := ((412354341868895399009677882311204896816240072475557111795969409 : Rat) / 36916989162098241533131700084045386819446244760731054032515435642121601)
def q11EdgeS005G021082P05LogP4 : Rat := ((306921582716044909246239912076056204501560685266913009230721625105746831498885009921 : Rat) / 12292353245035239677472114811008338375736840688625833590841252018225834777137905003398122508801)
def q11EdgeS005G021082P05LogP5 : Rat := ((228446383054873638431619975646271730465943691477635854895921589194955806605703512944128588711323302622849 : Rat) / 4093019277310431783567856001662721833755758909107354057720803659948176156861821629950334860144298587934743753982736001)
def q11EdgeS005G021082P05LogP6 : Rat := ((170036103258129861068114765985612240109899849752732210427124795023788240071967064983776268865115734003639042810402098063809281 : Rat) / 1362864088794479025471772123241508135584512377544593558375061526793868731550017229820622595627327417308439517091206204791859771143020470803201)
theorem q11EdgeS005G021082P05LogH6_exact : hsum (q11EdgeS005G021082P05LogY ^ 2) 6 0 = q11EdgeS005G021082P05LogH6 := by
  have hBridge1 : q11EdgeS005G021082P05LogY = N3.frac (27282139713) (577037953601) := by simp only [q11EdgeS005G021082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (577037953601 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (577037953601 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (332972799896029828867201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (27282139713 : Int) * (27282139713 : Int) * (332972799896029828867201 : Int) = (744315147319651722369 : Int) * 577037953601 * 577037953601 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogY) = N3.frac (744315147319651722369) (332972799896029828867201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P05LogY ^ 2) = (q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogY) := pow_two q11EdgeS005G021082P05LogY
  have hBridge8 : (q11EdgeS005G021082P05LogY ^ 2) = N3.frac (744315147319651722369) (332972799896029828867201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G021082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G021082P05LogH5_exact : hsum (q11EdgeS005G021082P05LogY ^ 2) 5 1 = q11EdgeS005G021082P05LogH5 := by
  have hBridge1 : q11EdgeS005G021082P05LogY = N3.frac (27282139713) (577037953601) := by simp only [q11EdgeS005G021082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (577037953601 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (577037953601 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (332972799896029828867201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (27282139713 : Int) * (27282139713 : Int) * (332972799896029828867201 : Int) = (744315147319651722369 : Int) * 577037953601 * 577037953601 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogY) = N3.frac (744315147319651722369) (332972799896029828867201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P05LogY ^ 2) = (q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogY) := pow_two q11EdgeS005G021082P05LogY
  have hBridge8 : (q11EdgeS005G021082P05LogY ^ 2) = N3.frac (744315147319651722369) (332972799896029828867201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (332972799896029828867201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (744315147319651722369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 332972799896029828867201 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P05LogY ^ 2) * q11EdgeS005G021082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G021082P05LogY ^ 2) * q11EdgeS005G021082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G021082P05LogY ^ 2) * q11EdgeS005G021082P05LogH6)) = q11EdgeS005G021082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P05LogY ^ 2) 5 0 q11EdgeS005G021082P05LogH6 q11EdgeS005G021082P05LogH5 q11EdgeS005G021082P05LogH6_exact hBridge32
theorem q11EdgeS005G021082P05LogH4_exact : hsum (q11EdgeS005G021082P05LogY ^ 2) 4 2 = q11EdgeS005G021082P05LogH4 := by
  have hBridge1 : q11EdgeS005G021082P05LogY = N3.frac (27282139713) (577037953601) := by simp only [q11EdgeS005G021082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (577037953601 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (577037953601 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (332972799896029828867201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (27282139713 : Int) * (27282139713 : Int) * (332972799896029828867201 : Int) = (744315147319651722369 : Int) * 577037953601 * 577037953601 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogY) = N3.frac (744315147319651722369) (332972799896029828867201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P05LogY ^ 2) = (q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogY) := pow_two q11EdgeS005G021082P05LogY
  have hBridge8 : (q11EdgeS005G021082P05LogY ^ 2) = N3.frac (744315147319651722369) (332972799896029828867201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P05LogH4 = N3.frac (3669399635182204983040532) (32964307189706953057852899) := by simp only [q11EdgeS005G021082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (332972799896029828867201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3662700798856328117539211 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (744315147319651722369 : Int) * (1 : Int) * (3662700798856328117539211 : Int) = (744315147319651722369 : Int) * 332972799896029828867201 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P05LogY ^ 2) * q11EdgeS005G021082P05LogH5) = N3.frac (744315147319651722369) (3662700798856328117539211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3662700798856328117539211 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (32964307189706953057852899 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3662700798856328117539211 + (744315147319651722369 : Int) * 9) * (32964307189706953057852899 : Int) = (3669399635182204983040532 : Int) * 9 * 3662700798856328117539211 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G021082P05LogY ^ 2) * q11EdgeS005G021082P05LogH5)) = N3.frac (3669399635182204983040532) (32964307189706953057852899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32964307189706953057852899 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (32964307189706953057852899 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3669399635182204983040532 : Int) * 32964307189706953057852899 = (3669399635182204983040532 : Int) * 32964307189706953057852899 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G021082P05LogY ^ 2) * q11EdgeS005G021082P05LogH5)) = q11EdgeS005G021082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P05LogY ^ 2) 4 1 q11EdgeS005G021082P05LogH5 q11EdgeS005G021082P05LogH4 q11EdgeS005G021082P05LogH5_exact hBridge32
theorem q11EdgeS005G021082P05LogH3_exact : hsum (q11EdgeS005G021082P05LogY ^ 2) 3 3 = q11EdgeS005G021082P05LogH3 := by
  have hBridge1 : q11EdgeS005G021082P05LogY = N3.frac (27282139713) (577037953601) := by simp only [q11EdgeS005G021082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (577037953601 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (577037953601 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (332972799896029828867201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (27282139713 : Int) * (27282139713 : Int) * (332972799896029828867201 : Int) = (744315147319651722369 : Int) * 577037953601 * 577037953601 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogY) = N3.frac (744315147319651722369) (332972799896029828867201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P05LogY ^ 2) = (q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogY) := pow_two q11EdgeS005G021082P05LogY
  have hBridge8 : (q11EdgeS005G021082P05LogY ^ 2) = N3.frac (744315147319651722369) (332972799896029828867201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P05LogH3 = N3.frac (1221703998855533101518236468380990201156981143095) (8537058181236317195052997079825730308106805228877) := by simp only [q11EdgeS005G021082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P05LogH4 = N3.frac (3669399635182204983040532) (32964307189706953057852899) := by simp only [q11EdgeS005G021082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (332972799896029828867201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32964307189706953057852899 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1219579740176616742150428154260818615443829318411 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (744315147319651722369 : Int) * (3669399635182204983040532 : Int) * (1219579740176616742150428154260818615443829318411 : Int) = (303465525559479909686902017167369387593117812 : Int) * 332972799896029828867201 * 32964307189706953057852899 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P05LogY ^ 2) * q11EdgeS005G021082P05LogH4) = N3.frac (303465525559479909686902017167369387593117812) (1219579740176616742150428154260818615443829318411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1219579740176616742150428154260818615443829318411 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (8537058181236317195052997079825730308106805228877 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1219579740176616742150428154260818615443829318411 + (303465525559479909686902017167369387593117812 : Int) * 7) * (8537058181236317195052997079825730308106805228877 : Int) = (1221703998855533101518236468380990201156981143095 : Int) * 7 * 1219579740176616742150428154260818615443829318411 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G021082P05LogY ^ 2) * q11EdgeS005G021082P05LogH4)) = N3.frac (1221703998855533101518236468380990201156981143095) (8537058181236317195052997079825730308106805228877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8537058181236317195052997079825730308106805228877 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8537058181236317195052997079825730308106805228877 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1221703998855533101518236468380990201156981143095 : Int) * 8537058181236317195052997079825730308106805228877 = (1221703998855533101518236468380990201156981143095 : Int) * 8537058181236317195052997079825730308106805228877 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G021082P05LogY ^ 2) * q11EdgeS005G021082P05LogH4)) = q11EdgeS005G021082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P05LogY ^ 2) 3 2 q11EdgeS005G021082P05LogH4 q11EdgeS005G021082P05LogH3 q11EdgeS005G021082P05LogH4_exact hBridge32
theorem q11EdgeS005G021082P05LogH2_exact : hsum (q11EdgeS005G021082P05LogY ^ 2) 2 4 = q11EdgeS005G021082P05LogH2 := by
  have hBridge1 : q11EdgeS005G021082P05LogY = N3.frac (27282139713) (577037953601) := by simp only [q11EdgeS005G021082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (577037953601 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (577037953601 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (332972799896029828867201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (27282139713 : Int) * (27282139713 : Int) * (332972799896029828867201 : Int) = (744315147319651722369 : Int) * 577037953601 * 577037953601 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogY) = N3.frac (744315147319651722369) (332972799896029828867201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P05LogY ^ 2) = (q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogY) := pow_two q11EdgeS005G021082P05LogY
  have hBridge8 : (q11EdgeS005G021082P05LogY ^ 2) = N3.frac (744315147319651722369) (332972799896029828867201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P05LogH2 = N3.frac (2847154829441010416749536796775743557045166493157773779298207400450323552) (14213040827407822990255704532357473925486804232881455802518442722216816385) := by simp only [q11EdgeS005G021082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P05LogH3 = N3.frac (1221703998855533101518236468380990201156981143095) (8537058181236317195052997079825730308106805228877) := by simp only [q11EdgeS005G021082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (332972799896029828867201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8537058181236317195052997079825730308106805228877 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2842608165481564598051140906471494785097360846576291160503688544443363277 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (744315147319651722369 : Int) * (1221703998855533101518236468380990201156981143095 : Int) * (2842608165481564598051140906471494785097360846576291160503688544443363277 : Int) = (909332791889163739679178060849754389561129316296523758903771201392055 : Int) * 332972799896029828867201 * 8537058181236317195052997079825730308106805228877 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P05LogY ^ 2) * q11EdgeS005G021082P05LogH3) = N3.frac (909332791889163739679178060849754389561129316296523758903771201392055) (2842608165481564598051140906471494785097360846576291160503688544443363277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2842608165481564598051140906471494785097360846576291160503688544443363277 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14213040827407822990255704532357473925486804232881455802518442722216816385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2842608165481564598051140906471494785097360846576291160503688544443363277 + (909332791889163739679178060849754389561129316296523758903771201392055 : Int) * 5) * (14213040827407822990255704532357473925486804232881455802518442722216816385 : Int) = (2847154829441010416749536796775743557045166493157773779298207400450323552 : Int) * 5 * 2842608165481564598051140906471494785097360846576291160503688544443363277 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G021082P05LogY ^ 2) * q11EdgeS005G021082P05LogH3)) = N3.frac (2847154829441010416749536796775743557045166493157773779298207400450323552) (14213040827407822990255704532357473925486804232881455802518442722216816385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14213040827407822990255704532357473925486804232881455802518442722216816385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14213040827407822990255704532357473925486804232881455802518442722216816385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2847154829441010416749536796775743557045166493157773779298207400450323552 : Int) * 14213040827407822990255704532357473925486804232881455802518442722216816385 = (2847154829441010416749536796775743557045166493157773779298207400450323552 : Int) * 14213040827407822990255704532357473925486804232881455802518442722216816385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G021082P05LogY ^ 2) * q11EdgeS005G021082P05LogH3)) = q11EdgeS005G021082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P05LogY ^ 2) 2 3 q11EdgeS005G021082P05LogH3 q11EdgeS005G021082P05LogH2 q11EdgeS005G021082P05LogH3_exact hBridge32
theorem q11EdgeS005G021082P05LogH1_exact : hsum (q11EdgeS005G021082P05LogY ^ 2) 1 5 = q11EdgeS005G021082P05LogH1 := by
  have hBridge1 : q11EdgeS005G021082P05LogY = N3.frac (27282139713) (577037953601) := by simp only [q11EdgeS005G021082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (577037953601 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (577037953601 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (332972799896029828867201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (27282139713 : Int) * (27282139713 : Int) * (332972799896029828867201 : Int) = (744315147319651722369 : Int) * 577037953601 * 577037953601 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogY) = N3.frac (744315147319651722369) (332972799896029828867201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P05LogY ^ 2) = (q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogY) := pow_two q11EdgeS005G021082P05LogY
  have hBridge8 : (q11EdgeS005G021082P05LogY ^ 2) = N3.frac (744315147319651722369) (332972799896029828867201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P05LogH1 = N3.frac (4738913540737519006450524696695025394504489721734478967349668049537897415935391136829137543692449) (14197667998015701827480292606714630823976050995362837797421646081050839167594280278924831497665155) := by simp only [q11EdgeS005G021082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P05LogH2 = N3.frac (2847154829441010416749536796775743557045166493157773779298207400450323552) (14213040827407822990255704532357473925486804232881455802518442722216816385) := by simp only [q11EdgeS005G021082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (332972799896029828867201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14213040827407822990255704532357473925486804232881455802518442722216816385 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4732555999338567275826764202238210274658683665120945932473882027016946389198093426308277165888385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (744315147319651722369 : Int) * (2847154829441010416749536796775743557045166493157773779298207400450323552 : Int) * (4732555999338567275826764202238210274658683665120945932473882027016946389198093426308277165888385 : Int) = (2119180466317243541253498152271706615268685537844344958595340840317008912432570173620125934688 : Int) * 332972799896029828867201 * 14213040827407822990255704532357473925486804232881455802518442722216816385 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P05LogY ^ 2) * q11EdgeS005G021082P05LogH2) = N3.frac (2119180466317243541253498152271706615268685537844344958595340840317008912432570173620125934688) (4732555999338567275826764202238210274658683665120945932473882027016946389198093426308277165888385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4732555999338567275826764202238210274658683665120945932473882027016946389198093426308277165888385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14197667998015701827480292606714630823976050995362837797421646081050839167594280278924831497665155 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4732555999338567275826764202238210274658683665120945932473882027016946389198093426308277165888385 + (2119180466317243541253498152271706615268685537844344958595340840317008912432570173620125934688 : Int) * 3) * (14197667998015701827480292606714630823976050995362837797421646081050839167594280278924831497665155 : Int) = (4738913540737519006450524696695025394504489721734478967349668049537897415935391136829137543692449 : Int) * 3 * 4732555999338567275826764202238210274658683665120945932473882027016946389198093426308277165888385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G021082P05LogY ^ 2) * q11EdgeS005G021082P05LogH2)) = N3.frac (4738913540737519006450524696695025394504489721734478967349668049537897415935391136829137543692449) (14197667998015701827480292606714630823976050995362837797421646081050839167594280278924831497665155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14197667998015701827480292606714630823976050995362837797421646081050839167594280278924831497665155 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14197667998015701827480292606714630823976050995362837797421646081050839167594280278924831497665155 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4738913540737519006450524696695025394504489721734478967349668049537897415935391136829137543692449 : Int) * 14197667998015701827480292606714630823976050995362837797421646081050839167594280278924831497665155 = (4738913540737519006450524696695025394504489721734478967349668049537897415935391136829137543692449 : Int) * 14197667998015701827480292606714630823976050995362837797421646081050839167594280278924831497665155 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G021082P05LogY ^ 2) * q11EdgeS005G021082P05LogH2)) = q11EdgeS005G021082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P05LogY ^ 2) 1 4 q11EdgeS005G021082P05LogH2 q11EdgeS005G021082P05LogH1 q11EdgeS005G021082P05LogH2_exact hBridge32
theorem q11EdgeS005G021082P05LogH0_exact : hsum (q11EdgeS005G021082P05LogY ^ 2) 0 6 = q11EdgeS005G021082P05LogH0 := by
  have hBridge1 : q11EdgeS005G021082P05LogY = N3.frac (27282139713) (577037953601) := by simp only [q11EdgeS005G021082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (577037953601 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (577037953601 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (332972799896029828867201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (27282139713 : Int) * (27282139713 : Int) * (332972799896029828867201 : Int) = (744315147319651722369 : Int) * 577037953601 * 577037953601 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogY) = N3.frac (744315147319651722369) (332972799896029828867201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P05LogY ^ 2) = (q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogY) := pow_two q11EdgeS005G021082P05LogY
  have hBridge8 : (q11EdgeS005G021082P05LogY ^ 2) = N3.frac (744315147319651722369) (332972799896029828867201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P05LogH0 = N3.frac (1576988170141252616281343240785081063356354406155884759440645129116947530159910683704230274085164221309986710721643257612) (1575812421764516236673624560640147905995967180006331312222509409080047820391801327530878921155554956354876345283353360385) := by simp only [q11EdgeS005G021082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P05LogH1 = N3.frac (4738913540737519006450524696695025394504489721734478967349668049537897415935391136829137543692449) (14197667998015701827480292606714630823976050995362837797421646081050839167594280278924831497665155) := by simp only [q11EdgeS005G021082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (332972799896029828867201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14197667998015701827480292606714630823976050995362837797421646081050839167594280278924831497665155 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1575812421764516236673624560640147905995967180006331312222509409080047820391801327530878921155554956354876345283353360385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (744315147319651722369 : Int) * (4738913540737519006450524696695025394504489721734478967349668049537897415935391136829137543692449 : Int) * (1575812421764516236673624560640147905995967180006331312222509409080047820391801327530878921155554956354876345283353360385 : Int) = (1175748376736379607718680144933157360387226149553447218135720036899709768109356173351352929609264955110365438289897227 : Int) * 332972799896029828867201 * 14197667998015701827480292606714630823976050995362837797421646081050839167594280278924831497665155 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P05LogY ^ 2) * q11EdgeS005G021082P05LogH1) = N3.frac (1175748376736379607718680144933157360387226149553447218135720036899709768109356173351352929609264955110365438289897227) (1575812421764516236673624560640147905995967180006331312222509409080047820391801327530878921155554956354876345283353360385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1575812421764516236673624560640147905995967180006331312222509409080047820391801327530878921155554956354876345283353360385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1575812421764516236673624560640147905995967180006331312222509409080047820391801327530878921155554956354876345283353360385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1575812421764516236673624560640147905995967180006331312222509409080047820391801327530878921155554956354876345283353360385 + (1175748376736379607718680144933157360387226149553447218135720036899709768109356173351352929609264955110365438289897227 : Int) * 1) * (1575812421764516236673624560640147905995967180006331312222509409080047820391801327530878921155554956354876345283353360385 : Int) = (1576988170141252616281343240785081063356354406155884759440645129116947530159910683704230274085164221309986710721643257612 : Int) * 1 * 1575812421764516236673624560640147905995967180006331312222509409080047820391801327530878921155554956354876345283353360385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G021082P05LogY ^ 2) * q11EdgeS005G021082P05LogH1)) = N3.frac (1576988170141252616281343240785081063356354406155884759440645129116947530159910683704230274085164221309986710721643257612) (1575812421764516236673624560640147905995967180006331312222509409080047820391801327530878921155554956354876345283353360385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1575812421764516236673624560640147905995967180006331312222509409080047820391801327530878921155554956354876345283353360385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1575812421764516236673624560640147905995967180006331312222509409080047820391801327530878921155554956354876345283353360385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1576988170141252616281343240785081063356354406155884759440645129116947530159910683704230274085164221309986710721643257612 : Int) * 1575812421764516236673624560640147905995967180006331312222509409080047820391801327530878921155554956354876345283353360385 = (1576988170141252616281343240785081063356354406155884759440645129116947530159910683704230274085164221309986710721643257612 : Int) * 1575812421764516236673624560640147905995967180006331312222509409080047820391801327530878921155554956354876345283353360385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G021082P05LogY ^ 2) * q11EdgeS005G021082P05LogH1)) = q11EdgeS005G021082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P05LogY ^ 2) 0 5 q11EdgeS005G021082P05LogH1 q11EdgeS005G021082P05LogH0 q11EdgeS005G021082P05LogH1_exact hBridge32
theorem q11EdgeS005G021082P05LogP0_exact : (q11EdgeS005G021082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G021082P05LogP0 := by
  have hBridge1 : q11EdgeS005G021082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G021082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G021082P05LogP1_exact : (q11EdgeS005G021082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G021082P05LogP1 := by
  have hBridge1 : q11EdgeS005G021082P05LogP1 = N3.frac (744315147319651722369) (332972799896029828867201) := by simp only [q11EdgeS005G021082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P05LogY = N3.frac (27282139713) (577037953601) := by simp only [q11EdgeS005G021082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (577037953601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (577037953601 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (332972799896029828867201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (27282139713 : Int) * (27282139713 : Int) * (332972799896029828867201 : Int) = (744315147319651722369 : Int) * 577037953601 * 577037953601 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogY) = N3.frac (744315147319651722369) (332972799896029828867201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P05LogY ^ 2) = (q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogY) := pow_two q11EdgeS005G021082P05LogY
  have hBridge10 : (q11EdgeS005G021082P05LogY ^ 2) = N3.frac (744315147319651722369) (332972799896029828867201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (332972799896029828867201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (332972799896029828867201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (744315147319651722369 : Int) * (332972799896029828867201 : Int) = (744315147319651722369 : Int) * 1 * 332972799896029828867201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P05LogP0 * (q11EdgeS005G021082P05LogY ^ 2)) = N3.frac (744315147319651722369) (332972799896029828867201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (332972799896029828867201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (332972799896029828867201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (744315147319651722369 : Int) * 332972799896029828867201 = (744315147319651722369 : Int) * 332972799896029828867201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P05LogP0 * (q11EdgeS005G021082P05LogY ^ 2)) = q11EdgeS005G021082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P05LogY ^ 2) 0 q11EdgeS005G021082P05LogP0 q11EdgeS005G021082P05LogP1 q11EdgeS005G021082P05LogP0_exact hBridge19
theorem q11EdgeS005G021082P05LogP2_exact : (q11EdgeS005G021082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G021082P05LogP2 := by
  have hBridge1 : q11EdgeS005G021082P05LogP2 = N3.frac (554005038529474846549948070099468254972161) (110870885470601522013675286750983510494893574401) := by simp only [q11EdgeS005G021082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P05LogP1 = N3.frac (744315147319651722369) (332972799896029828867201) := by simp only [q11EdgeS005G021082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P05LogY = N3.frac (27282139713) (577037953601) := by simp only [q11EdgeS005G021082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (577037953601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (577037953601 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (332972799896029828867201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (27282139713 : Int) * (27282139713 : Int) * (332972799896029828867201 : Int) = (744315147319651722369 : Int) * 577037953601 * 577037953601 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogY) = N3.frac (744315147319651722369) (332972799896029828867201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P05LogY ^ 2) = (q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogY) := pow_two q11EdgeS005G021082P05LogY
  have hBridge10 : (q11EdgeS005G021082P05LogY ^ 2) = N3.frac (744315147319651722369) (332972799896029828867201) := hBridge9.trans hBridge8
  have hInt11 : (332972799896029828867201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (332972799896029828867201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (110870885470601522013675286750983510494893574401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (744315147319651722369 : Int) * (744315147319651722369 : Int) * (110870885470601522013675286750983510494893574401 : Int) = (554005038529474846549948070099468254972161 : Int) * 332972799896029828867201 * 332972799896029828867201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P05LogP1 * (q11EdgeS005G021082P05LogY ^ 2)) = N3.frac (554005038529474846549948070099468254972161) (110870885470601522013675286750983510494893574401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (110870885470601522013675286750983510494893574401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (110870885470601522013675286750983510494893574401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (554005038529474846549948070099468254972161 : Int) * 110870885470601522013675286750983510494893574401 = (554005038529474846549948070099468254972161 : Int) * 110870885470601522013675286750983510494893574401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P05LogP1 * (q11EdgeS005G021082P05LogY ^ 2)) = q11EdgeS005G021082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P05LogY ^ 2) 1 q11EdgeS005G021082P05LogP1 q11EdgeS005G021082P05LogP2 q11EdgeS005G021082P05LogP1_exact hBridge19
theorem q11EdgeS005G021082P05LogP3_exact : (q11EdgeS005G021082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G021082P05LogP3 := by
  have hBridge1 : q11EdgeS005G021082P05LogP3 = N3.frac (412354341868895399009677882311204896816240072475557111795969409) (36916989162098241533131700084045386819446244760731054032515435642121601) := by simp only [q11EdgeS005G021082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P05LogP2 = N3.frac (554005038529474846549948070099468254972161) (110870885470601522013675286750983510494893574401) := by simp only [q11EdgeS005G021082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P05LogY = N3.frac (27282139713) (577037953601) := by simp only [q11EdgeS005G021082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (577037953601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (577037953601 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (332972799896029828867201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (27282139713 : Int) * (27282139713 : Int) * (332972799896029828867201 : Int) = (744315147319651722369 : Int) * 577037953601 * 577037953601 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogY) = N3.frac (744315147319651722369) (332972799896029828867201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P05LogY ^ 2) = (q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogY) := pow_two q11EdgeS005G021082P05LogY
  have hBridge10 : (q11EdgeS005G021082P05LogY ^ 2) = N3.frac (744315147319651722369) (332972799896029828867201) := hBridge9.trans hBridge8
  have hInt11 : (110870885470601522013675286750983510494893574401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (332972799896029828867201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (36916989162098241533131700084045386819446244760731054032515435642121601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (554005038529474846549948070099468254972161 : Int) * (744315147319651722369 : Int) * (36916989162098241533131700084045386819446244760731054032515435642121601 : Int) = (412354341868895399009677882311204896816240072475557111795969409 : Int) * 110870885470601522013675286750983510494893574401 * 332972799896029828867201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P05LogP2 * (q11EdgeS005G021082P05LogY ^ 2)) = N3.frac (412354341868895399009677882311204896816240072475557111795969409) (36916989162098241533131700084045386819446244760731054032515435642121601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (36916989162098241533131700084045386819446244760731054032515435642121601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (36916989162098241533131700084045386819446244760731054032515435642121601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (412354341868895399009677882311204896816240072475557111795969409 : Int) * 36916989162098241533131700084045386819446244760731054032515435642121601 = (412354341868895399009677882311204896816240072475557111795969409 : Int) * 36916989162098241533131700084045386819446244760731054032515435642121601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P05LogP2 * (q11EdgeS005G021082P05LogY ^ 2)) = q11EdgeS005G021082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P05LogY ^ 2) 2 q11EdgeS005G021082P05LogP2 q11EdgeS005G021082P05LogP3 q11EdgeS005G021082P05LogP2_exact hBridge19
theorem q11EdgeS005G021082P05LogP4_exact : (q11EdgeS005G021082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G021082P05LogP4 := by
  have hBridge1 : q11EdgeS005G021082P05LogP4 = N3.frac (306921582716044909246239912076056204501560685266913009230721625105746831498885009921) (12292353245035239677472114811008338375736840688625833590841252018225834777137905003398122508801) := by simp only [q11EdgeS005G021082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P05LogP3 = N3.frac (412354341868895399009677882311204896816240072475557111795969409) (36916989162098241533131700084045386819446244760731054032515435642121601) := by simp only [q11EdgeS005G021082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P05LogY = N3.frac (27282139713) (577037953601) := by simp only [q11EdgeS005G021082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (577037953601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (577037953601 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (332972799896029828867201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (27282139713 : Int) * (27282139713 : Int) * (332972799896029828867201 : Int) = (744315147319651722369 : Int) * 577037953601 * 577037953601 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogY) = N3.frac (744315147319651722369) (332972799896029828867201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P05LogY ^ 2) = (q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogY) := pow_two q11EdgeS005G021082P05LogY
  have hBridge10 : (q11EdgeS005G021082P05LogY ^ 2) = N3.frac (744315147319651722369) (332972799896029828867201) := hBridge9.trans hBridge8
  have hInt11 : (36916989162098241533131700084045386819446244760731054032515435642121601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (332972799896029828867201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12292353245035239677472114811008338375736840688625833590841252018225834777137905003398122508801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (412354341868895399009677882311204896816240072475557111795969409 : Int) * (744315147319651722369 : Int) * (12292353245035239677472114811008338375736840688625833590841252018225834777137905003398122508801 : Int) = (306921582716044909246239912076056204501560685266913009230721625105746831498885009921 : Int) * 36916989162098241533131700084045386819446244760731054032515435642121601 * 332972799896029828867201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P05LogP3 * (q11EdgeS005G021082P05LogY ^ 2)) = N3.frac (306921582716044909246239912076056204501560685266913009230721625105746831498885009921) (12292353245035239677472114811008338375736840688625833590841252018225834777137905003398122508801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12292353245035239677472114811008338375736840688625833590841252018225834777137905003398122508801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (12292353245035239677472114811008338375736840688625833590841252018225834777137905003398122508801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (306921582716044909246239912076056204501560685266913009230721625105746831498885009921 : Int) * 12292353245035239677472114811008338375736840688625833590841252018225834777137905003398122508801 = (306921582716044909246239912076056204501560685266913009230721625105746831498885009921 : Int) * 12292353245035239677472114811008338375736840688625833590841252018225834777137905003398122508801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P05LogP3 * (q11EdgeS005G021082P05LogY ^ 2)) = q11EdgeS005G021082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P05LogY ^ 2) 3 q11EdgeS005G021082P05LogP3 q11EdgeS005G021082P05LogP4 q11EdgeS005G021082P05LogP3_exact hBridge19
theorem q11EdgeS005G021082P05LogP5_exact : (q11EdgeS005G021082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G021082P05LogP5 := by
  have hBridge1 : q11EdgeS005G021082P05LogP5 = N3.frac (228446383054873638431619975646271730465943691477635854895921589194955806605703512944128588711323302622849) (4093019277310431783567856001662721833755758909107354057720803659948176156861821629950334860144298587934743753982736001) := by simp only [q11EdgeS005G021082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P05LogP4 = N3.frac (306921582716044909246239912076056204501560685266913009230721625105746831498885009921) (12292353245035239677472114811008338375736840688625833590841252018225834777137905003398122508801) := by simp only [q11EdgeS005G021082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P05LogY = N3.frac (27282139713) (577037953601) := by simp only [q11EdgeS005G021082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (577037953601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (577037953601 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (332972799896029828867201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (27282139713 : Int) * (27282139713 : Int) * (332972799896029828867201 : Int) = (744315147319651722369 : Int) * 577037953601 * 577037953601 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogY) = N3.frac (744315147319651722369) (332972799896029828867201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P05LogY ^ 2) = (q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogY) := pow_two q11EdgeS005G021082P05LogY
  have hBridge10 : (q11EdgeS005G021082P05LogY ^ 2) = N3.frac (744315147319651722369) (332972799896029828867201) := hBridge9.trans hBridge8
  have hInt11 : (12292353245035239677472114811008338375736840688625833590841252018225834777137905003398122508801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (332972799896029828867201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4093019277310431783567856001662721833755758909107354057720803659948176156861821629950334860144298587934743753982736001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (306921582716044909246239912076056204501560685266913009230721625105746831498885009921 : Int) * (744315147319651722369 : Int) * (4093019277310431783567856001662721833755758909107354057720803659948176156861821629950334860144298587934743753982736001 : Int) = (228446383054873638431619975646271730465943691477635854895921589194955806605703512944128588711323302622849 : Int) * 12292353245035239677472114811008338375736840688625833590841252018225834777137905003398122508801 * 332972799896029828867201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P05LogP4 * (q11EdgeS005G021082P05LogY ^ 2)) = N3.frac (228446383054873638431619975646271730465943691477635854895921589194955806605703512944128588711323302622849) (4093019277310431783567856001662721833755758909107354057720803659948176156861821629950334860144298587934743753982736001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4093019277310431783567856001662721833755758909107354057720803659948176156861821629950334860144298587934743753982736001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4093019277310431783567856001662721833755758909107354057720803659948176156861821629950334860144298587934743753982736001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (228446383054873638431619975646271730465943691477635854895921589194955806605703512944128588711323302622849 : Int) * 4093019277310431783567856001662721833755758909107354057720803659948176156861821629950334860144298587934743753982736001 = (228446383054873638431619975646271730465943691477635854895921589194955806605703512944128588711323302622849 : Int) * 4093019277310431783567856001662721833755758909107354057720803659948176156861821629950334860144298587934743753982736001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P05LogP4 * (q11EdgeS005G021082P05LogY ^ 2)) = q11EdgeS005G021082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P05LogY ^ 2) 4 q11EdgeS005G021082P05LogP4 q11EdgeS005G021082P05LogP5 q11EdgeS005G021082P05LogP4_exact hBridge19
theorem q11EdgeS005G021082P05LogP6_exact : (q11EdgeS005G021082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G021082P05LogP6 := by
  have hBridge1 : q11EdgeS005G021082P05LogP6 = N3.frac (170036103258129861068114765985612240109899849752732210427124795023788240071967064983776268865115734003639042810402098063809281) (1362864088794479025471772123241508135584512377544593558375061526793868731550017229820622595627327417308439517091206204791859771143020470803201) := by simp only [q11EdgeS005G021082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P05LogP5 = N3.frac (228446383054873638431619975646271730465943691477635854895921589194955806605703512944128588711323302622849) (4093019277310431783567856001662721833755758909107354057720803659948176156861821629950334860144298587934743753982736001) := by simp only [q11EdgeS005G021082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P05LogY = N3.frac (27282139713) (577037953601) := by simp only [q11EdgeS005G021082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (577037953601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (577037953601 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (332972799896029828867201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (27282139713 : Int) * (27282139713 : Int) * (332972799896029828867201 : Int) = (744315147319651722369 : Int) * 577037953601 * 577037953601 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogY) = N3.frac (744315147319651722369) (332972799896029828867201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P05LogY ^ 2) = (q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogY) := pow_two q11EdgeS005G021082P05LogY
  have hBridge10 : (q11EdgeS005G021082P05LogY ^ 2) = N3.frac (744315147319651722369) (332972799896029828867201) := hBridge9.trans hBridge8
  have hInt11 : (4093019277310431783567856001662721833755758909107354057720803659948176156861821629950334860144298587934743753982736001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (332972799896029828867201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1362864088794479025471772123241508135584512377544593558375061526793868731550017229820622595627327417308439517091206204791859771143020470803201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (228446383054873638431619975646271730465943691477635854895921589194955806605703512944128588711323302622849 : Int) * (744315147319651722369 : Int) * (1362864088794479025471772123241508135584512377544593558375061526793868731550017229820622595627327417308439517091206204791859771143020470803201 : Int) = (170036103258129861068114765985612240109899849752732210427124795023788240071967064983776268865115734003639042810402098063809281 : Int) * 4093019277310431783567856001662721833755758909107354057720803659948176156861821629950334860144298587934743753982736001 * 332972799896029828867201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P05LogP5 * (q11EdgeS005G021082P05LogY ^ 2)) = N3.frac (170036103258129861068114765985612240109899849752732210427124795023788240071967064983776268865115734003639042810402098063809281) (1362864088794479025471772123241508135584512377544593558375061526793868731550017229820622595627327417308439517091206204791859771143020470803201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1362864088794479025471772123241508135584512377544593558375061526793868731550017229820622595627327417308439517091206204791859771143020470803201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1362864088794479025471772123241508135584512377544593558375061526793868731550017229820622595627327417308439517091206204791859771143020470803201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (170036103258129861068114765985612240109899849752732210427124795023788240071967064983776268865115734003639042810402098063809281 : Int) * 1362864088794479025471772123241508135584512377544593558375061526793868731550017229820622595627327417308439517091206204791859771143020470803201 = (170036103258129861068114765985612240109899849752732210427124795023788240071967064983776268865115734003639042810402098063809281 : Int) * 1362864088794479025471772123241508135584512377544593558375061526793868731550017229820622595627327417308439517091206204791859771143020470803201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P05LogP5 * (q11EdgeS005G021082P05LogY ^ 2)) = q11EdgeS005G021082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P05LogY ^ 2) 5 q11EdgeS005G021082P05LogP5 q11EdgeS005G021082P05LogP6 q11EdgeS005G021082P05LogP5_exact hBridge19
def q11EdgeS005G021082P05LogPositive : QI := ⟨((52023287381 : Rat) / 549755813888), ((26011643691 : Rat) / 274877906944)⟩
theorem q11EdgeS005G021082P05LogPositive_exact : logPos q11EdgeS005G021082P05LogArgument q11EdgeS005G021082P05LogK = q11EdgeS005G021082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G021082P05LogArgument q11EdgeS005G021082P05LogK q11EdgeS005G021082P05LogDown q11EdgeS005G021082P05LogUp q11EdgeS005G021082P05LogY q11EdgeS005G021082P05LogH0 q11EdgeS005G021082P05LogP6 q11EdgeS005G021082P05LogPositive
    q11EdgeS005G021082P05LogDown_exact q11EdgeS005G021082P05LogUp_exact q11EdgeS005G021082P05LogY_exact q11EdgeS005G021082P05LogH0_exact q11EdgeS005G021082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P05LogDown = N3.frac (302160046657) (274877906944) := by simp only [q11EdgeS005G021082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G021082P05LogUp = N3.frac (1208640186629) (1099511627776) := by simp only [q11EdgeS005G021082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G021082P05LogY = N3.frac (27282139713) (577037953601) := by simp only [q11EdgeS005G021082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G021082P05LogH0 = N3.frac (1576988170141252616281343240785081063356354406155884759440645129116947530159910683704230274085164221309986710721643257612) (1575812421764516236673624560640147905995967180006331312222509409080047820391801327530878921155554956354876345283353360385) := by simp only [q11EdgeS005G021082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G021082P05LogP6 = N3.frac (170036103258129861068114765985612240109899849752732210427124795023788240071967064983776268865115734003639042810402098063809281) (1362864088794479025471772123241508135584512377544593558375061526793868731550017229820622595627327417308439517091206204791859771143020470803201) := by simp only [q11EdgeS005G021082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (302160046657 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G021082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (577037953601 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 577037953601 ≤ (27282139713 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G021082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (577037953601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1575812421764516236673624560640147905995967180006331312222509409080047820391801327530878921155554956354876345283353360385 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (909303575114032362725886103803163678237878219309612222628485828584518562278105436076573514800508058208510716619708111567527061496385 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (27282139713 : Int) * (1576988170141252616281343240785081063356354406155884759440645129116947530159910683704230274085164221309986710721643257612 : Int) * (909303575114032362725886103803163678237878219309612222628485828584518562278105436076573514800508058208510716619708111567527061496385 : Int) = (43023611583541868822214384810406781376518665615087995264187076143421486833912964504420162706715733546327909324081186407115034745356 : Int) * 577037953601 * 1575812421764516236673624560640147905995967180006331312222509409080047820391801327530878921155554956354876345283353360385 := by decide +kernel
  have hBridge21 : (q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogH0) = N3.frac (43023611583541868822214384810406781376518665615087995264187076143421486833912964504420162706715733546327909324081186407115034745356) (909303575114032362725886103803163678237878219309612222628485828584518562278105436076573514800508058208510716619708111567527061496385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (909303575114032362725886103803163678237878219309612222628485828584518562278105436076573514800508058208510716619708111567527061496385 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (909303575114032362725886103803163678237878219309612222628485828584518562278105436076573514800508058208510716619708111567527061496385 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (43023611583541868822214384810406781376518665615087995264187076143421486833912964504420162706715733546327909324081186407115034745356 : Int) * (909303575114032362725886103803163678237878219309612222628485828584518562278105436076573514800508058208510716619708111567527061496385 : Int) = (86047223167083737644428769620813562753037331230175990528374152286842973667825929008840325413431467092655818648162372814230069490712 : Int) * 1 * 909303575114032362725886103803163678237878219309612222628485828584518562278105436076573514800508058208510716619708111567527061496385 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogH0)) = N3.frac (86047223167083737644428769620813562753037331230175990528374152286842973667825929008840325413431467092655818648162372814230069490712) (909303575114032362725886103803163678237878219309612222628485828584518562278105436076573514800508058208510716619708111567527061496385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (577037953601 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1362864088794479025471772123241508135584512377544593558375061526793868731550017229820622595627327417308439517091206204791859771143020470803201 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (786424304834257731925148139586278625258679870327787372046032238253600643407443567071982974888533943716462486368990292485808482483324725166330673840276801 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (27282139713 : Int) * (170036103258129861068114765985612240109899849752732210427124795023788240071967064983776268865115734003639042810402098063809281 : Int) * (786424304834257731925148139586278625258679870327787372046032238253600643407443567071982974888533943716462486368990292485808482483324725166330673840276801 : Int) = (4638948725342393372757586455137773282521190175391748668348134062725477924169790641621934245511939407001825216374978209085171593228076353 : Int) * 577037953601 * 1362864088794479025471772123241508135584512377544593558375061526793868731550017229820622595627327417308439517091206204791859771143020470803201 := by decide +kernel
  have hBridge31 : (q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogP6) = N3.frac (4638948725342393372757586455137773282521190175391748668348134062725477924169790641621934245511939407001825216374978209085171593228076353) (786424304834257731925148139586278625258679870327787372046032238253600643407443567071982974888533943716462486368990292485808482483324725166330673840276801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (577037953601 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (577037953601 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (332972799896029828867201 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (27282139713 : Int) * (27282139713 : Int) * (332972799896029828867201 : Int) = (744315147319651722369 : Int) * 577037953601 * 577037953601 := by decide +kernel
  have hBridge36 : (q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogY) = N3.frac (744315147319651722369) (332972799896029828867201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G021082P05LogY ^ 2) = (q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogY) := pow_two q11EdgeS005G021082P05LogY
  have hBridge38 : (q11EdgeS005G021082P05LogY ^ 2) = N3.frac (744315147319651722369) (332972799896029828867201) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (332972799896029828867201 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (332972799896029828867201 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 332972799896029828867201 - (744315147319651722369 : Int) * 1) * (332972799896029828867201 : Int) = (332228484748710177144832 : Int) * 1 * 332972799896029828867201 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G021082P05LogY ^ 2)) = N3.frac (332228484748710177144832) (332972799896029828867201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (786424304834257731925148139586278625258679870327787372046032238253600643407443567071982974888533943716462486368990292485808482483324725166330673840276801 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (332972799896029828867201 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (784666360874597246227053165439827599073913400148895186706559234573260403129220693944046138748416786872831362408121493666950403323229243922432149560492032 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (332228484748710177144832 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4638948725342393372757586455137773282521190175391748668348134062725477924169790641621934245511939407001825216374978209085171593228076353 : Int) * 332972799896029828867201 * (784666360874597246227053165439827599073913400148895186706559234573260403129220693944046138748416786872831362408121493666950403323229243922432149560492032 : Int) = (4638948725342393372757586455137773282521190175391748668348134062725477924169790641621934245511939407001825216374978209085171593228076353 : Int) * 786424304834257731925148139586278625258679870327787372046032238253600643407443567071982974888533943716462486368990292485808482483324725166330673840276801 * (332228484748710177144832 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogP6) / ((1 : Rat) - (q11EdgeS005G021082P05LogY ^ 2))) = N3.frac (4638948725342393372757586455137773282521190175391748668348134062725477924169790641621934245511939407001825216374978209085171593228076353) (784666360874597246227053165439827599073913400148895186706559234573260403129220693944046138748416786872831362408121493666950403323229243922432149560492032) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (784666360874597246227053165439827599073913400148895186706559234573260403129220693944046138748416786872831362408121493666950403323229243922432149560492032 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (392333180437298623113526582719913799536956700074447593353279617286630201564610346972023069374208393436415681204060746833475201661614621961216074780246016 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (4638948725342393372757586455137773282521190175391748668348134062725477924169790641621934245511939407001825216374978209085171593228076353 : Int) * (392333180437298623113526582719913799536956700074447593353279617286630201564610346972023069374208393436415681204060746833475201661614621961216074780246016 : Int) = (4638948725342393372757586455137773282521190175391748668348134062725477924169790641621934245511939407001825216374978209085171593228076353 : Int) * 1 * 784666360874597246227053165439827599073913400148895186706559234573260403129220693944046138748416786872831362408121493666950403323229243922432149560492032 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogP6) / ((1 : Rat) - (q11EdgeS005G021082P05LogY ^ 2)))) = N3.frac (4638948725342393372757586455137773282521190175391748668348134062725477924169790641621934245511939407001825216374978209085171593228076353) (392333180437298623113526582719913799536956700074447593353279617286630201564610346972023069374208393436415681204060746833475201661614621961216074780246016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G021082P05LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G021082P05LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G021082P05LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G021082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1208640186629 : Int) * 274877906944 - (302160046657 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge70 : (q11EdgeS005G021082P05LogUp - q11EdgeS005G021082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1208640186628 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (302160046657 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 274877906944 * (1208640186628 : Int) = (1 : Int) * 1099511627776 * (302160046657 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G021082P05LogUp - q11EdgeS005G021082P05LogDown) / q11EdgeS005G021082P05LogDown) = N3.frac (1) (1208640186628) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (909303575114032362725886103803163678237878219309612222628485828584518562278105436076573514800508058208510716619708111567527061496385 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (392333180437298623113526582719913799536956700074447593353279617286630201564610346972023069374208393436415681204060746833475201661614621961216074780246016 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (21578324924051424271243962049595258974532618504094617634430378950764661086053569083461268815581461639002862466223341075841136091388804207866884112913530880 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((86047223167083737644428769620813562753037331230175990528374152286842973667825929008840325413431467092655818648162372814230069490712 : Int) * 392333180437298623113526582719913799536956700074447593353279617286630201564610346972023069374208393436415681204060746833475201661614621961216074780246016 - (4638948725342393372757586455137773282521190175391748668348134062725477924169790641621934245511939407001825216374978209085171593228076353 : Int) * 909303575114032362725886103803163678237878219309612222628485828584518562278105436076573514800508058208510716619708111567527061496385) * (21578324924051424271243962049595258974532618504094617634430378950764661086053569083461268815581461639002862466223341075841136091388804207866884112913530880 : Int) = (2041952754973881213351424276770153345282024393462189594194590350983905985768795891566641026792075361173985359546763624044152243308108219397837429634572041 : Int) * 909303575114032362725886103803163678237878219309612222628485828584518562278105436076573514800508058208510716619708111567527061496385 * 392333180437298623113526582719913799536956700074447593353279617286630201564610346972023069374208393436415681204060746833475201661614621961216074780246016 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogP6) / ((1 : Rat) - (q11EdgeS005G021082P05LogY ^ 2))))) = N3.frac (2041952754973881213351424276770153345282024393462189594194590350983905985768795891566641026792075361173985359546763624044152243308108219397837429634572041) (21578324924051424271243962049595258974532618504094617634430378950764661086053569083461268815581461639002862466223341075841136091388804207866884112913530880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G021082P05LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (21578324924051424271243962049595258974532618504094617634430378950764661086053569083461268815581461639002862466223341075841136091388804207866884112913530880 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (21578324924051424271243962049595258974532618504094617634430378950764661086053569083461268815581461639002862466223341075841136091388804207866884112913530880 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((2041952754973881213351424276770153345282024393462189594194590350983905985768795891566641026792075361173985359546763624044152243308108219397837429634572041 : Int) * 1 + (0 : Int) * 21578324924051424271243962049595258974532618504094617634430378950764661086053569083461268815581461639002862466223341075841136091388804207866884112913530880) * (21578324924051424271243962049595258974532618504094617634430378950764661086053569083461268815581461639002862466223341075841136091388804207866884112913530880 : Int) = (2041952754973881213351424276770153345282024393462189594194590350983905985768795891566641026792075361173985359546763624044152243308108219397837429634572041 : Int) * 21578324924051424271243962049595258974532618504094617634430378950764661086053569083461268815581461639002862466223341075841136091388804207866884112913530880 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogP6) / ((1 : Rat) - (q11EdgeS005G021082P05LogY ^ 2))))) + ((q11EdgeS005G021082P05LogK : Rat) * L2.lo)) = N3.frac (2041952754973881213351424276770153345282024393462189594194590350983905985768795891566641026792075361173985359546763624044152243308108219397837429634572041) (21578324924051424271243962049595258974532618504094617634430378950764661086053569083461268815581461639002862466223341075841136091388804207866884112913530880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (909303575114032362725886103803163678237878219309612222628485828584518562278105436076573514800508058208510716619708111567527061496385 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (392333180437298623113526582719913799536956700074447593353279617286630201564610346972023069374208393436415681204060746833475201661614621961216074780246016 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (21578324924051424271243962049595258974532618504094617634430378950764661086053569083461268815581461639002862466223341075841136091388804207866884112913530880 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((86047223167083737644428769620813562753037331230175990528374152286842973667825929008840325413431467092655818648162372814230069490712 : Int) * 392333180437298623113526582719913799536956700074447593353279617286630201564610346972023069374208393436415681204060746833475201661614621961216074780246016 + (4638948725342393372757586455137773282521190175391748668348134062725477924169790641621934245511939407001825216374978209085171593228076353 : Int) * 909303575114032362725886103803163678237878219309612222628485828584518562278105436076573514800508058208510716619708111567527061496385) * (21578324924051424271243962049595258974532618504094617634430378950764661086053569083461268815581461639002862466223341075841136091388804207866884112913530880 : Int) = (2041952754973881723635784064433424348616534458617250671525509644076259504063542791369212685469045939586752365860098394244926044555711218766712684722970871 : Int) * 909303575114032362725886103803163678237878219309612222628485828584518562278105436076573514800508058208510716619708111567527061496385 * 392333180437298623113526582719913799536956700074447593353279617286630201564610346972023069374208393436415681204060746833475201661614621961216074780246016 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogP6) / ((1 : Rat) - (q11EdgeS005G021082P05LogY ^ 2))))) = N3.frac (2041952754973881723635784064433424348616534458617250671525509644076259504063542791369212685469045939586752365860098394244926044555711218766712684722970871) (21578324924051424271243962049595258974532618504094617634430378950764661086053569083461268815581461639002862466223341075841136091388804207866884112913530880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (21578324924051424271243962049595258974532618504094617634430378950764661086053569083461268815581461639002862466223341075841136091388804207866884112913530880 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1208640186628 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (21578324924051424271243962049595258974532618504094617634430378950764661086053569083461268815581461639002862466223341075841136091388804207866884112913530880 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((2041952754973881723635784064433424348616534458617250671525509644076259504063542791369212685469045939586752365860098394244926044555711218766712684722970871 : Int) * 1208640186628 + (1 : Int) * 21578324924051424271243962049595258974532618504094617634430378950764661086053569083461268815581461639002862466223341075841136091388804207866884112913530880) * (21578324924051424271243962049595258974532618504094617634430378950764661086053569083461268815581461639002862466223341075841136091388804207866884112913530880 : Int) = (2041952754991735113886072743146993675375187940762927260601466216394573642540205507697849952233794290662445870199252761681484536021989838308298761967427831 : Int) * 21578324924051424271243962049595258974532618504094617634430378950764661086053569083461268815581461639002862466223341075841136091388804207866884112913530880 * 1208640186628 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogP6) / ((1 : Rat) - (q11EdgeS005G021082P05LogY ^ 2))))) + ((q11EdgeS005G021082P05LogUp - q11EdgeS005G021082P05LogDown) / q11EdgeS005G021082P05LogDown)) = N3.frac (2041952754991735113886072743146993675375187940762927260601466216394573642540205507697849952233794290662445870199252761681484536021989838308298761967427831) (21578324924051424271243962049595258974532618504094617634430378950764661086053569083461268815581461639002862466223341075841136091388804207866884112913530880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G021082P05LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (21578324924051424271243962049595258974532618504094617634430378950764661086053569083461268815581461639002862466223341075841136091388804207866884112913530880 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (21578324924051424271243962049595258974532618504094617634430378950764661086053569083461268815581461639002862466223341075841136091388804207866884112913530880 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((2041952754991735113886072743146993675375187940762927260601466216394573642540205507697849952233794290662445870199252761681484536021989838308298761967427831 : Int) * 1 + (0 : Int) * 21578324924051424271243962049595258974532618504094617634430378950764661086053569083461268815581461639002862466223341075841136091388804207866884112913530880) * (21578324924051424271243962049595258974532618504094617634430378950764661086053569083461268815581461639002862466223341075841136091388804207866884112913530880 : Int) = (2041952754991735113886072743146993675375187940762927260601466216394573642540205507697849952233794290662445870199252761681484536021989838308298761967427831 : Int) * 21578324924051424271243962049595258974532618504094617634430378950764661086053569083461268815581461639002862466223341075841136091388804207866884112913530880 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogP6) / ((1 : Rat) - (q11EdgeS005G021082P05LogY ^ 2))))) + ((q11EdgeS005G021082P05LogUp - q11EdgeS005G021082P05LogDown) / q11EdgeS005G021082P05LogDown)) + ((q11EdgeS005G021082P05LogK : Rat) * L2.hi)) = N3.frac (2041952754991735113886072743146993675375187940762927260601466216394573642540205507697849952233794290662445870199252761681484536021989838308298761967427831) (21578324924051424271243962049595258974532618504094617634430378950764661086053569083461268815581461639002862466223341075841136091388804207866884112913530880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (21578324924051424271243962049595258974532618504094617634430378950764661086053569083461268815581461639002862466223341075841136091388804207866884112913530880 : Nat) := by decide +kernel
  have hInt113 : (104046574762 : Int) * 21578324924051424271243962049595258974532618504094617634430378950764661086053569083461268815581461639002862466223341075841136091388804207866884112913530880 ≤ (2041952754973881213351424276770153345282024393462189594194590350983905985768795891566641026792075361173985359546763624044152243308108219397837429634572041 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (2041952754973881213351424276770153345282024393462189594194590350983905985768795891566641026792075361173985359546763624044152243308108219397837429634572041 : Int) * 1099511627776 < ((104046574762 : Int)+1) * 21578324924051424271243962049595258974532618504094617634430378950764661086053569083461268815581461639002862466223341075841136091388804207866884112913530880 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogP6) / ((1 : Rat) - (q11EdgeS005G021082P05LogY ^ 2))))) + ((q11EdgeS005G021082P05LogK : Rat) * L2.lo))) = N3.frac (104046574762) 1099511627776 := root129_rdn_cert (104046574762 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (21578324924051424271243962049595258974532618504094617634430378950764661086053569083461268815581461639002862466223341075841136091388804207866884112913530880 : Nat) := by decide +kernel
  have hInt117 : ((104046574764 : Int)-1) * 21578324924051424271243962049595258974532618504094617634430378950764661086053569083461268815581461639002862466223341075841136091388804207866884112913530880 < (2041952754991735113886072743146993675375187940762927260601466216394573642540205507697849952233794290662445870199252761681484536021989838308298761967427831 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (2041952754991735113886072743146993675375187940762927260601466216394573642540205507697849952233794290662445870199252761681484536021989838308298761967427831 : Int) * 1099511627776 ≤ (104046574764 : Int) * 21578324924051424271243962049595258974532618504094617634430378950764661086053569083461268815581461639002862466223341075841136091388804207866884112913530880 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogP6) / ((1 : Rat) - (q11EdgeS005G021082P05LogY ^ 2))))) + ((q11EdgeS005G021082P05LogUp - q11EdgeS005G021082P05LogDown) / q11EdgeS005G021082P05LogDown)) + ((q11EdgeS005G021082P05LogK : Rat) * L2.hi))) = N3.frac (104046574764) 1099511627776 := root129_rup_cert (104046574764 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G021082P05LogPositive.lo = N3.frac (52023287381) (549755813888) := by simp only [q11EdgeS005G021082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G021082P05LogPositive.hi = N3.frac (26011643691) (274877906944) := by simp only [q11EdgeS005G021082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (104046574762 : Int) * 549755813888 = (52023287381 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogP6) / ((1 : Rat) - (q11EdgeS005G021082P05LogY ^ 2))))) + ((q11EdgeS005G021082P05LogK : Rat) * L2.lo))) = q11EdgeS005G021082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (104046574764 : Int) * 274877906944 = (26011643691 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G021082P05LogY * q11EdgeS005G021082P05LogP6) / ((1 : Rat) - (q11EdgeS005G021082P05LogY ^ 2))))) + ((q11EdgeS005G021082P05LogUp - q11EdgeS005G021082P05LogDown) / q11EdgeS005G021082P05LogDown)) + ((q11EdgeS005G021082P05LogK : Rat) * L2.hi))) = q11EdgeS005G021082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G021082P05LogValue : QI := ⟨((52023287381 : Rat) / 549755813888), ((26011643691 : Rat) / 274877906944)⟩
theorem q11EdgeS005G021082P05LogValue_exact : logI q11EdgeS005G021082P05LogArgument = q11EdgeS005G021082P05LogValue := by
  refine q11LogI082_exact q11EdgeS005G021082P05LogArgument q11EdgeS005G021082P05LogK q11EdgeS005G021082P05LogPositive q11EdgeS005G021082P05LogValue q11EdgeS005G021082P05LogK_exact q11EdgeS005G021082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P05LogArgument = N3.frac (185625824747690882366329404141783787147311449) (168865602007663495242524511972297124506250000) := by simp only [q11EdgeS005G021082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (168865602007663495242524511972297124506250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 168865602007663495242524511972297124506250000 < (185625824747690882366329404141783787147311449 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G021082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082P05LogPositive.lo = N3.frac (52023287381) (549755813888) := by simp only [q11EdgeS005G021082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G021082P05LogPositive.hi = N3.frac (26011643691) (274877906944) := by simp only [q11EdgeS005G021082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G021082P05LogValue.lo = N3.frac (52023287381) (549755813888) := by simp only [q11EdgeS005G021082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G021082P05LogValue.hi = N3.frac (26011643691) (274877906944) := by simp only [q11EdgeS005G021082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (52023287381 : Int) * 549755813888 = (52023287381 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G021082P05LogPositive.lo = q11EdgeS005G021082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (26011643691 : Int) * 274877906944 = (26011643691 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G021082P05LogPositive.hi = q11EdgeS005G021082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G021082P05AtanMagnitude : Rat := ((6930799529763946950107 : Rat) / 11729869676425000000000)
def q11EdgeS005G021082P05AtanReduced : Rat := ((6930799529763946950107 : Rat) / 11729869676425000000000)
def q11EdgeS005G021082P05AtanRatio : Rat := ((2131729383102893900214 : Rat) / 30390538882613946950107)
def q11EdgeS005G021082P05AtanDown : Rat := ((77124701639 : Rat) / 1099511627776)
def q11EdgeS005G021082P05AtanUp : Rat := ((9640587705 : Rat) / 137438953472)
def q11EdgeS005G021082P05AtanIndex : Nat := 2
theorem q11EdgeS005G021082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G021082P05AtanArgument = q11EdgeS005G021082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS005G021082P05AtanArgument = N3.frac (-6930799529763946950107) (11729869676425000000000) := by simp only [q11EdgeS005G021082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (11729869676425000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-6930799529763946950107 : Int) * 1 < (0 : Int) * 11729869676425000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G021082P05AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G021082P05AtanArgument) = N3.frac (6930799529763946950107) (11729869676425000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-6930799529763946950107) (11729869676425000000000))
  have hBridge8 : q11EdgeS005G021082P05AtanMagnitude = N3.frac (6930799529763946950107) (11729869676425000000000) := by simp only [q11EdgeS005G021082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (11729869676425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11729869676425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (6930799529763946950107 : Int) * 11729869676425000000000 = (6930799529763946950107 : Int) * 11729869676425000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G021082P05AtanArgument) = q11EdgeS005G021082P05AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G021082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS005G021082P05AtanMagnitude = q11EdgeS005G021082P05AtanReduced := by
  have hBridge1 : q11EdgeS005G021082P05AtanMagnitude = N3.frac (6930799529763946950107) (11729869676425000000000) := by simp only [q11EdgeS005G021082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (11729869676425000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (6930799529763946950107 : Int) * 1 ≤ (1 : Int) * 11729869676425000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G021082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G021082P05AtanReduced = N3.frac (6930799529763946950107) (11729869676425000000000) := by simp only [q11EdgeS005G021082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (11729869676425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (11729869676425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (6930799529763946950107 : Int) * 11729869676425000000000 = (6930799529763946950107 : Int) * 11729869676425000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G021082P05AtanMagnitude = q11EdgeS005G021082P05AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G021082P05AtanIndex_exact : atIdx q11EdgeS005G021082P05AtanReduced = q11EdgeS005G021082P05AtanIndex := by
  have hBridge1 : q11EdgeS005G021082P05AtanReduced = N3.frac (6930799529763946950107) (11729869676425000000000) := by simp only [q11EdgeS005G021082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (11729869676425000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 11729869676425000000000 ≤ (6930799529763946950107 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G021082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (11729869676425000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 11729869676425000000000 ≤ (6930799529763946950107 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G021082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (11729869676425000000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (6930799529763946950107 : Int) * 8 < (5 : Int) * 11729869676425000000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G021082P05AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G021082P05AtanIndex]
theorem q11EdgeS005G021082P05AtanRatio_exact : (q11EdgeS005G021082P05AtanReduced - (q11EdgeS005G021082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS005G021082P05AtanReduced * ((q11EdgeS005G021082P05AtanIndex : Rat) / 4)) = q11EdgeS005G021082P05AtanRatio := by
  have hBridge1 : q11EdgeS005G021082P05AtanReduced = N3.frac (6930799529763946950107) (11729869676425000000000) := by simp only [q11EdgeS005G021082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G021082P05AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G021082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G021082P05AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G021082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11729869676425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11729869676425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((6930799529763946950107 : Int) * 2 - (1 : Int) * 11729869676425000000000) * (11729869676425000000000 : Int) = (1065864691551446950107 : Int) * 11729869676425000000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G021082P05AtanReduced - ((q11EdgeS005G021082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (1065864691551446950107) (11729869676425000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11729869676425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6930799529763946950107 : Int) * (1 : Int) * (23459739352850000000000 : Int) = (6930799529763946950107 : Int) * 11729869676425000000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082P05AtanReduced * ((q11EdgeS005G021082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (6930799529763946950107) (23459739352850000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 23459739352850000000000 + (6930799529763946950107 : Int) * 1) * (23459739352850000000000 : Int) = (30390538882613946950107 : Int) * 1 * 23459739352850000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G021082P05AtanReduced * ((q11EdgeS005G021082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (30390538882613946950107) (23459739352850000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (11729869676425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (30390538882613946950107 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (30390538882613946950107 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1065864691551446950107 : Int) * 23459739352850000000000 * (30390538882613946950107 : Int) = (2131729383102893900214 : Int) * 11729869676425000000000 * (30390538882613946950107 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G021082P05AtanReduced - ((q11EdgeS005G021082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G021082P05AtanReduced * ((q11EdgeS005G021082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2131729383102893900214) (30390538882613946950107) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G021082P05AtanRatio = N3.frac (2131729383102893900214) (30390538882613946950107) := by simp only [q11EdgeS005G021082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (30390538882613946950107 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (30390538882613946950107 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (2131729383102893900214 : Int) * 30390538882613946950107 = (2131729383102893900214 : Int) * 30390538882613946950107 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G021082P05AtanReduced - ((q11EdgeS005G021082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G021082P05AtanReduced * ((q11EdgeS005G021082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G021082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G021082P05AtanDown_exact : rdn q11EdgeS005G021082P05AtanRatio = q11EdgeS005G021082P05AtanDown := by
  have hBridge1 : q11EdgeS005G021082P05AtanRatio = N3.frac (2131729383102893900214) (30390538882613946950107) := by simp only [q11EdgeS005G021082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (30390538882613946950107 : Nat) := by decide +kernel
  have hInt3 : (77124701639 : Int) * 30390538882613946950107 ≤ (2131729383102893900214 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (2131729383102893900214 : Int) * 1099511627776 < ((77124701639 : Int)+1) * 30390538882613946950107 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G021082P05AtanRatio) = N3.frac (77124701639) 1099511627776 := root129_rdn_cert (77124701639 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G021082P05AtanDown = N3.frac (77124701639) (1099511627776) := by simp only [q11EdgeS005G021082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (77124701639 : Int) * 1099511627776 = (77124701639 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G021082P05AtanRatio) = q11EdgeS005G021082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G021082P05AtanUp_exact : rup q11EdgeS005G021082P05AtanRatio = q11EdgeS005G021082P05AtanUp := by
  have hBridge1 : q11EdgeS005G021082P05AtanRatio = N3.frac (2131729383102893900214) (30390538882613946950107) := by simp only [q11EdgeS005G021082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (30390538882613946950107 : Nat) := by decide +kernel
  have hInt3 : ((77124701640 : Int)-1) * 30390538882613946950107 < (2131729383102893900214 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (2131729383102893900214 : Int) * 1099511627776 ≤ (77124701640 : Int) * 30390538882613946950107 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G021082P05AtanRatio) = N3.frac (77124701640) 1099511627776 := root129_rup_cert (77124701640 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G021082P05AtanUp = N3.frac (9640587705) (137438953472) := by simp only [q11EdgeS005G021082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (77124701640 : Int) * 137438953472 = (9640587705 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G021082P05AtanRatio) = q11EdgeS005G021082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G021082P05AtanH0 : Rat := ((8932864353115322988955160021186276018970891752845910510429304187462534509839869676695616688578211376061850625559407071696373 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G021082P05AtanH1 : Rat := ((2459807376424048178264550955099385658081829714843927769970939866196355695819345225369325258910184827 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G021082P05AtanH2 : Rat := ((1220138217670838326470397550549721397046361189200620240885005713087997340693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G021082P05AtanH3 : Rat := ((144137187486776297051515067973098767881574909378015 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G021082P05AtanH4 : Rat := ((13244650039334777998191047 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G021082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G021082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G021082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G021082P05AtanP1 : Rat := ((5948219602904769286321 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G021082P05AtanP2 : Rat := ((35381316444380571213182852789953811677715041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G021082P05AtanP3 : Rat := ((210455840051041384866690836482953418161642427356633555305577254161 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G021082P05AtanP4 : Rat := ((1251837553337395026182343832440351618611616564749985457216241151504744279240178797631681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G021082P05AtanP5 : Rat := ((7446204674413837784078022479985757332086138617127295225997523998060239103790971906831300207292613903389535601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G021082P05AtanP6 : Rat := ((44291660611589515056370638993754870939727701442482019023234433017562174407014404729148831897871305363056007544529402970576391813921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G021082P05AtanH6_exact : hsum (-q11EdgeS005G021082P05AtanDown ^ 2) 6 0 = q11EdgeS005G021082P05AtanH6 := by
  have hBridge1 : q11EdgeS005G021082P05AtanDown = N3.frac (77124701639) (1099511627776) := by simp only [q11EdgeS005G021082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77124701639 : Int) * (77124701639 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5948219602904769286321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082P05AtanDown * q11EdgeS005G021082P05AtanDown) = N3.frac (5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P05AtanDown ^ 2) = (q11EdgeS005G021082P05AtanDown * q11EdgeS005G021082P05AtanDown) := pow_two q11EdgeS005G021082P05AtanDown
  have hBridge8 : (q11EdgeS005G021082P05AtanDown ^ 2) = N3.frac (5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P05AtanDown ^ 2)) = N3.frac (-5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G021082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G021082P05AtanH5_exact : hsum (-q11EdgeS005G021082P05AtanDown ^ 2) 5 1 = q11EdgeS005G021082P05AtanH5 := by
  have hBridge1 : q11EdgeS005G021082P05AtanDown = N3.frac (77124701639) (1099511627776) := by simp only [q11EdgeS005G021082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77124701639 : Int) * (77124701639 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5948219602904769286321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082P05AtanDown * q11EdgeS005G021082P05AtanDown) = N3.frac (5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P05AtanDown ^ 2) = (q11EdgeS005G021082P05AtanDown * q11EdgeS005G021082P05AtanDown) := pow_two q11EdgeS005G021082P05AtanDown
  have hBridge8 : (q11EdgeS005G021082P05AtanDown ^ 2) = N3.frac (5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P05AtanDown ^ 2)) = N3.frac (-5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-5948219602904769286321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P05AtanDown ^ 2)) * q11EdgeS005G021082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G021082P05AtanDown ^ 2)) * q11EdgeS005G021082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G021082P05AtanDown ^ 2)) * q11EdgeS005G021082P05AtanH6)) = q11EdgeS005G021082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P05AtanDown ^ 2) 5 0 q11EdgeS005G021082P05AtanH6 q11EdgeS005G021082P05AtanH5 q11EdgeS005G021082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_521d25de455ec0ac : q11EdgeS005G021082P05AtanH4 = N3.frac (13244650039334777998191047) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G021082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P05AtanH4_exact : hsum (-q11EdgeS005G021082P05AtanDown ^ 2) 4 2 = q11EdgeS005G021082P05AtanH4 := by
  have hBridge1 : q11EdgeS005G021082P05AtanDown = N3.frac (77124701639) (1099511627776) := by simp only [q11EdgeS005G021082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77124701639 : Int) * (77124701639 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5948219602904769286321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082P05AtanDown * q11EdgeS005G021082P05AtanDown) = N3.frac (5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P05AtanDown ^ 2) = (q11EdgeS005G021082P05AtanDown * q11EdgeS005G021082P05AtanDown) := pow_two q11EdgeS005G021082P05AtanDown
  have hBridge8 : (q11EdgeS005G021082P05AtanDown ^ 2) = N3.frac (5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P05AtanDown ^ 2)) = N3.frac (-5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P05AtanH4 = N3.frac (13244650039334777998191047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_521d25de455ec0ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5948219602904769286321 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5948219602904769286321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P05AtanDown ^ 2)) * q11EdgeS005G021082P05AtanH5) = N3.frac (-5948219602904769286321) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5948219602904769286321 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13244650039334777998191047 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G021082P05AtanDown ^ 2)) * q11EdgeS005G021082P05AtanH5)) = N3.frac (13244650039334777998191047) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13244650039334777998191047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13244650039334777998191047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G021082P05AtanDown ^ 2)) * q11EdgeS005G021082P05AtanH5)) = q11EdgeS005G021082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P05AtanDown ^ 2) 4 1 q11EdgeS005G021082P05AtanH5 q11EdgeS005G021082P05AtanH4 q11EdgeS005G021082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c766261ae00c6890 : q11EdgeS005G021082P05AtanH3 = N3.frac (144137187486776297051515067973098767881574909378015) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G021082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P05AtanH3_exact : hsum (-q11EdgeS005G021082P05AtanDown ^ 2) 3 3 = q11EdgeS005G021082P05AtanH3 := by
  have hBridge1 : q11EdgeS005G021082P05AtanDown = N3.frac (77124701639) (1099511627776) := by simp only [q11EdgeS005G021082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77124701639 : Int) * (77124701639 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5948219602904769286321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082P05AtanDown * q11EdgeS005G021082P05AtanDown) = N3.frac (5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P05AtanDown ^ 2) = (q11EdgeS005G021082P05AtanDown * q11EdgeS005G021082P05AtanDown) := pow_two q11EdgeS005G021082P05AtanDown
  have hBridge8 : (q11EdgeS005G021082P05AtanDown ^ 2) = N3.frac (5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P05AtanDown ^ 2)) = N3.frac (-5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P05AtanH3 = N3.frac (144137187486776297051515067973098767881574909378015) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c766261ae00c6890
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P05AtanH4 = N3.frac (13244650039334777998191047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_521d25de455ec0ac
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5948219602904769286321 : Int) * (13244650039334777998191047 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-78782086997584550092818637973321580623201768087 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P05AtanDown ^ 2)) * q11EdgeS005G021082P05AtanH4) = N3.frac (-78782086997584550092818637973321580623201768087) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-78782086997584550092818637973321580623201768087 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144137187486776297051515067973098767881574909378015 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G021082P05AtanDown ^ 2)) * q11EdgeS005G021082P05AtanH4)) = N3.frac (144137187486776297051515067973098767881574909378015) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144137187486776297051515067973098767881574909378015 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144137187486776297051515067973098767881574909378015 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G021082P05AtanDown ^ 2)) * q11EdgeS005G021082P05AtanH4)) = q11EdgeS005G021082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P05AtanDown ^ 2) 3 2 q11EdgeS005G021082P05AtanH4 q11EdgeS005G021082P05AtanH3 q11EdgeS005G021082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e0d77ebf1f74ab6c : q11EdgeS005G021082P05AtanH2 = N3.frac (1220138217670838326470397550549721397046361189200620240885005713087997340693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G021082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P05AtanH2_exact : hsum (-q11EdgeS005G021082P05AtanDown ^ 2) 2 4 = q11EdgeS005G021082P05AtanH2 := by
  have hBridge1 : q11EdgeS005G021082P05AtanDown = N3.frac (77124701639) (1099511627776) := by simp only [q11EdgeS005G021082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77124701639 : Int) * (77124701639 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5948219602904769286321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082P05AtanDown * q11EdgeS005G021082P05AtanDown) = N3.frac (5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P05AtanDown ^ 2) = (q11EdgeS005G021082P05AtanDown * q11EdgeS005G021082P05AtanDown) := pow_two q11EdgeS005G021082P05AtanDown
  have hBridge8 : (q11EdgeS005G021082P05AtanDown ^ 2) = N3.frac (5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P05AtanDown ^ 2)) = N3.frac (-5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P05AtanH2 = N3.frac (1220138217670838326470397550549721397046361189200620240885005713087997340693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e0d77ebf1f74ab6c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P05AtanH3 = N3.frac (144137187486776297051515067973098767881574909378015) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c766261ae00c6890
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5948219602904769286321 : Int) * (144137187486776297051515067973098767881574909378015 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-857359644116402786165523493024226884417030266836739418653476881557632815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P05AtanDown ^ 2)) * q11EdgeS005G021082P05AtanH3) = N3.frac (-857359644116402786165523493024226884417030266836739418653476881557632815) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-857359644116402786165523493024226884417030266836739418653476881557632815 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220138217670838326470397550549721397046361189200620240885005713087997340693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G021082P05AtanDown ^ 2)) * q11EdgeS005G021082P05AtanH3)) = N3.frac (1220138217670838326470397550549721397046361189200620240885005713087997340693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220138217670838326470397550549721397046361189200620240885005713087997340693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220138217670838326470397550549721397046361189200620240885005713087997340693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G021082P05AtanDown ^ 2)) * q11EdgeS005G021082P05AtanH3)) = q11EdgeS005G021082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P05AtanDown ^ 2) 2 3 q11EdgeS005G021082P05AtanH3 q11EdgeS005G021082P05AtanH2 q11EdgeS005G021082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0576753d5c968fac : q11EdgeS005G021082P05AtanH1 = N3.frac (2459807376424048178264550955099385658081829714843927769970939866196355695819345225369325258910184827) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G021082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P05AtanH1_exact : hsum (-q11EdgeS005G021082P05AtanDown ^ 2) 1 5 = q11EdgeS005G021082P05AtanH1 := by
  have hBridge1 : q11EdgeS005G021082P05AtanDown = N3.frac (77124701639) (1099511627776) := by simp only [q11EdgeS005G021082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77124701639 : Int) * (77124701639 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5948219602904769286321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082P05AtanDown * q11EdgeS005G021082P05AtanDown) = N3.frac (5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P05AtanDown ^ 2) = (q11EdgeS005G021082P05AtanDown * q11EdgeS005G021082P05AtanDown) := pow_two q11EdgeS005G021082P05AtanDown
  have hBridge8 : (q11EdgeS005G021082P05AtanDown ^ 2) = N3.frac (5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P05AtanDown ^ 2)) = N3.frac (-5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P05AtanH1 = N3.frac (2459807376424048178264550955099385658081829714843927769970939866196355695819345225369325258910184827) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0576753d5c968fac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P05AtanH2 = N3.frac (1220138217670838326470397550549721397046361189200620240885005713087997340693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e0d77ebf1f74ab6c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5948219602904769286321 : Int) * (1220138217670838326470397550549721397046361189200620240885005713087997340693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-7257650064602966901699115526447034284294008478006179317893190838308087457294609907195951501560453 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P05AtanDown ^ 2)) * q11EdgeS005G021082P05AtanH2) = N3.frac (-7257650064602966901699115526447034284294008478006179317893190838308087457294609907195951501560453) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-7257650064602966901699115526447034284294008478006179317893190838308087457294609907195951501560453 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2459807376424048178264550955099385658081829714843927769970939866196355695819345225369325258910184827 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G021082P05AtanDown ^ 2)) * q11EdgeS005G021082P05AtanH2)) = N3.frac (2459807376424048178264550955099385658081829714843927769970939866196355695819345225369325258910184827) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2459807376424048178264550955099385658081829714843927769970939866196355695819345225369325258910184827 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2459807376424048178264550955099385658081829714843927769970939866196355695819345225369325258910184827 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G021082P05AtanDown ^ 2)) * q11EdgeS005G021082P05AtanH2)) = q11EdgeS005G021082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P05AtanDown ^ 2) 1 4 q11EdgeS005G021082P05AtanH2 q11EdgeS005G021082P05AtanH1 q11EdgeS005G021082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_835b73ed66297f7b : q11EdgeS005G021082P05AtanH0 = N3.frac (8932864353115322988955160021186276018970891752845910510429304187462534509839869676695616688578211376061850625559407071696373) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G021082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P05AtanH0_exact : hsum (-q11EdgeS005G021082P05AtanDown ^ 2) 0 6 = q11EdgeS005G021082P05AtanH0 := by
  have hBridge1 : q11EdgeS005G021082P05AtanDown = N3.frac (77124701639) (1099511627776) := by simp only [q11EdgeS005G021082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77124701639 : Int) * (77124701639 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5948219602904769286321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082P05AtanDown * q11EdgeS005G021082P05AtanDown) = N3.frac (5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P05AtanDown ^ 2) = (q11EdgeS005G021082P05AtanDown * q11EdgeS005G021082P05AtanDown) := pow_two q11EdgeS005G021082P05AtanDown
  have hBridge8 : (q11EdgeS005G021082P05AtanDown ^ 2) = N3.frac (5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P05AtanDown ^ 2)) = N3.frac (-5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P05AtanH0 = N3.frac (8932864353115322988955160021186276018970891752845910510429304187462534509839869676695616688578211376061850625559407071696373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_835b73ed66297f7b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P05AtanH1 = N3.frac (2459807376424048178264550955099385658081829714843927769970939866196355695819345225369325258910184827) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0576753d5c968fac
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5948219602904769286321 : Int) * (2459807376424048178264550955099385658081829714843927769970939866196355695819345225369325258910184827 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-14631474455815274202599909804160125581538819307348961528930482950809500448485062696104460537466209863553865326162992851467 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P05AtanDown ^ 2)) * q11EdgeS005G021082P05AtanH1) = N3.frac (-14631474455815274202599909804160125581538819307348961528930482950809500448485062696104460537466209863553865326162992851467) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-14631474455815274202599909804160125581538819307348961528930482950809500448485062696104460537466209863553865326162992851467 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8932864353115322988955160021186276018970891752845910510429304187462534509839869676695616688578211376061850625559407071696373 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G021082P05AtanDown ^ 2)) * q11EdgeS005G021082P05AtanH1)) = N3.frac (8932864353115322988955160021186276018970891752845910510429304187462534509839869676695616688578211376061850625559407071696373) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8932864353115322988955160021186276018970891752845910510429304187462534509839869676695616688578211376061850625559407071696373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8932864353115322988955160021186276018970891752845910510429304187462534509839869676695616688578211376061850625559407071696373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G021082P05AtanDown ^ 2)) * q11EdgeS005G021082P05AtanH1)) = q11EdgeS005G021082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P05AtanDown ^ 2) 0 5 q11EdgeS005G021082P05AtanH1 q11EdgeS005G021082P05AtanH0 q11EdgeS005G021082P05AtanH1_exact hBridge33
theorem q11EdgeS005G021082P05AtanP0_exact : (q11EdgeS005G021082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G021082P05AtanP0 := by
  have hBridge1 : q11EdgeS005G021082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G021082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ec64baa92902e7a7 : q11EdgeS005G021082P05AtanP1 = N3.frac (5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G021082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P05AtanP1_exact : (q11EdgeS005G021082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G021082P05AtanP1 := by
  have hBridge1 : q11EdgeS005G021082P05AtanP1 = N3.frac (5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ec64baa92902e7a7
  have hBridge2 : q11EdgeS005G021082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P05AtanDown = N3.frac (77124701639) (1099511627776) := by simp only [q11EdgeS005G021082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77124701639 : Int) * (77124701639 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5948219602904769286321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082P05AtanDown * q11EdgeS005G021082P05AtanDown) = N3.frac (5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P05AtanDown ^ 2) = (q11EdgeS005G021082P05AtanDown * q11EdgeS005G021082P05AtanDown) := pow_two q11EdgeS005G021082P05AtanDown
  have hBridge10 : (q11EdgeS005G021082P05AtanDown ^ 2) = N3.frac (5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5948219602904769286321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5948219602904769286321 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P05AtanP0 * (q11EdgeS005G021082P05AtanDown ^ 2)) = N3.frac (5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5948219602904769286321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5948219602904769286321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P05AtanP0 * (q11EdgeS005G021082P05AtanDown ^ 2)) = q11EdgeS005G021082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P05AtanDown ^ 2) 0 q11EdgeS005G021082P05AtanP0 q11EdgeS005G021082P05AtanP1 q11EdgeS005G021082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f5b6cf513e4f295e : q11EdgeS005G021082P05AtanP2 = N3.frac (35381316444380571213182852789953811677715041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G021082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P05AtanP2_exact : (q11EdgeS005G021082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G021082P05AtanP2 := by
  have hBridge1 : q11EdgeS005G021082P05AtanP2 = N3.frac (35381316444380571213182852789953811677715041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f5b6cf513e4f295e
  have hBridge2 : q11EdgeS005G021082P05AtanP1 = N3.frac (5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ec64baa92902e7a7
  have hBridge3 : q11EdgeS005G021082P05AtanDown = N3.frac (77124701639) (1099511627776) := by simp only [q11EdgeS005G021082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77124701639 : Int) * (77124701639 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5948219602904769286321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082P05AtanDown * q11EdgeS005G021082P05AtanDown) = N3.frac (5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P05AtanDown ^ 2) = (q11EdgeS005G021082P05AtanDown * q11EdgeS005G021082P05AtanDown) := pow_two q11EdgeS005G021082P05AtanDown
  have hBridge10 : (q11EdgeS005G021082P05AtanDown ^ 2) = N3.frac (5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5948219602904769286321 : Int) * (5948219602904769286321 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (35381316444380571213182852789953811677715041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P05AtanP1 * (q11EdgeS005G021082P05AtanDown ^ 2)) = N3.frac (35381316444380571213182852789953811677715041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35381316444380571213182852789953811677715041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (35381316444380571213182852789953811677715041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P05AtanP1 * (q11EdgeS005G021082P05AtanDown ^ 2)) = q11EdgeS005G021082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P05AtanDown ^ 2) 1 q11EdgeS005G021082P05AtanP1 q11EdgeS005G021082P05AtanP2 q11EdgeS005G021082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_878e7648f38bcfeb : q11EdgeS005G021082P05AtanP3 = N3.frac (210455840051041384866690836482953418161642427356633555305577254161) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G021082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P05AtanP3_exact : (q11EdgeS005G021082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G021082P05AtanP3 := by
  have hBridge1 : q11EdgeS005G021082P05AtanP3 = N3.frac (210455840051041384866690836482953418161642427356633555305577254161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_878e7648f38bcfeb
  have hBridge2 : q11EdgeS005G021082P05AtanP2 = N3.frac (35381316444380571213182852789953811677715041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f5b6cf513e4f295e
  have hBridge3 : q11EdgeS005G021082P05AtanDown = N3.frac (77124701639) (1099511627776) := by simp only [q11EdgeS005G021082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77124701639 : Int) * (77124701639 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5948219602904769286321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082P05AtanDown * q11EdgeS005G021082P05AtanDown) = N3.frac (5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P05AtanDown ^ 2) = (q11EdgeS005G021082P05AtanDown * q11EdgeS005G021082P05AtanDown) := pow_two q11EdgeS005G021082P05AtanDown
  have hBridge10 : (q11EdgeS005G021082P05AtanDown ^ 2) = N3.frac (5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35381316444380571213182852789953811677715041 : Int) * (5948219602904769286321 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (210455840051041384866690836482953418161642427356633555305577254161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P05AtanP2 * (q11EdgeS005G021082P05AtanDown ^ 2)) = N3.frac (210455840051041384866690836482953418161642427356633555305577254161) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (210455840051041384866690836482953418161642427356633555305577254161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (210455840051041384866690836482953418161642427356633555305577254161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P05AtanP2 * (q11EdgeS005G021082P05AtanDown ^ 2)) = q11EdgeS005G021082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P05AtanDown ^ 2) 2 q11EdgeS005G021082P05AtanP2 q11EdgeS005G021082P05AtanP3 q11EdgeS005G021082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2020daca973328d5 : q11EdgeS005G021082P05AtanP4 = N3.frac (1251837553337395026182343832440351618611616564749985457216241151504744279240178797631681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G021082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P05AtanP4_exact : (q11EdgeS005G021082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G021082P05AtanP4 := by
  have hBridge1 : q11EdgeS005G021082P05AtanP4 = N3.frac (1251837553337395026182343832440351618611616564749985457216241151504744279240178797631681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2020daca973328d5
  have hBridge2 : q11EdgeS005G021082P05AtanP3 = N3.frac (210455840051041384866690836482953418161642427356633555305577254161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_878e7648f38bcfeb
  have hBridge3 : q11EdgeS005G021082P05AtanDown = N3.frac (77124701639) (1099511627776) := by simp only [q11EdgeS005G021082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77124701639 : Int) * (77124701639 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5948219602904769286321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082P05AtanDown * q11EdgeS005G021082P05AtanDown) = N3.frac (5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P05AtanDown ^ 2) = (q11EdgeS005G021082P05AtanDown * q11EdgeS005G021082P05AtanDown) := pow_two q11EdgeS005G021082P05AtanDown
  have hBridge10 : (q11EdgeS005G021082P05AtanDown ^ 2) = N3.frac (5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (210455840051041384866690836482953418161642427356633555305577254161 : Int) * (5948219602904769286321 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1251837553337395026182343832440351618611616564749985457216241151504744279240178797631681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P05AtanP3 * (q11EdgeS005G021082P05AtanDown ^ 2)) = N3.frac (1251837553337395026182343832440351618611616564749985457216241151504744279240178797631681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1251837553337395026182343832440351618611616564749985457216241151504744279240178797631681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1251837553337395026182343832440351618611616564749985457216241151504744279240178797631681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P05AtanP3 * (q11EdgeS005G021082P05AtanDown ^ 2)) = q11EdgeS005G021082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P05AtanDown ^ 2) 3 q11EdgeS005G021082P05AtanP3 q11EdgeS005G021082P05AtanP4 q11EdgeS005G021082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fa05677a2bd29c30 : q11EdgeS005G021082P05AtanP5 = N3.frac (7446204674413837784078022479985757332086138617127295225997523998060239103790971906831300207292613903389535601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G021082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P05AtanP5_exact : (q11EdgeS005G021082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G021082P05AtanP5 := by
  have hBridge1 : q11EdgeS005G021082P05AtanP5 = N3.frac (7446204674413837784078022479985757332086138617127295225997523998060239103790971906831300207292613903389535601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fa05677a2bd29c30
  have hBridge2 : q11EdgeS005G021082P05AtanP4 = N3.frac (1251837553337395026182343832440351618611616564749985457216241151504744279240178797631681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2020daca973328d5
  have hBridge3 : q11EdgeS005G021082P05AtanDown = N3.frac (77124701639) (1099511627776) := by simp only [q11EdgeS005G021082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77124701639 : Int) * (77124701639 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5948219602904769286321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082P05AtanDown * q11EdgeS005G021082P05AtanDown) = N3.frac (5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P05AtanDown ^ 2) = (q11EdgeS005G021082P05AtanDown * q11EdgeS005G021082P05AtanDown) := pow_two q11EdgeS005G021082P05AtanDown
  have hBridge10 : (q11EdgeS005G021082P05AtanDown ^ 2) = N3.frac (5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1251837553337395026182343832440351618611616564749985457216241151504744279240178797631681 : Int) * (5948219602904769286321 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (7446204674413837784078022479985757332086138617127295225997523998060239103790971906831300207292613903389535601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P05AtanP4 * (q11EdgeS005G021082P05AtanDown ^ 2)) = N3.frac (7446204674413837784078022479985757332086138617127295225997523998060239103790971906831300207292613903389535601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7446204674413837784078022479985757332086138617127295225997523998060239103790971906831300207292613903389535601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (7446204674413837784078022479985757332086138617127295225997523998060239103790971906831300207292613903389535601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P05AtanP4 * (q11EdgeS005G021082P05AtanDown ^ 2)) = q11EdgeS005G021082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P05AtanDown ^ 2) 4 q11EdgeS005G021082P05AtanP4 q11EdgeS005G021082P05AtanP5 q11EdgeS005G021082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bf301541ac241032 : q11EdgeS005G021082P05AtanP6 = N3.frac (44291660611589515056370638993754870939727701442482019023234433017562174407014404729148831897871305363056007544529402970576391813921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G021082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P05AtanP6_exact : (q11EdgeS005G021082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G021082P05AtanP6 := by
  have hBridge1 : q11EdgeS005G021082P05AtanP6 = N3.frac (44291660611589515056370638993754870939727701442482019023234433017562174407014404729148831897871305363056007544529402970576391813921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bf301541ac241032
  have hBridge2 : q11EdgeS005G021082P05AtanP5 = N3.frac (7446204674413837784078022479985757332086138617127295225997523998060239103790971906831300207292613903389535601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fa05677a2bd29c30
  have hBridge3 : q11EdgeS005G021082P05AtanDown = N3.frac (77124701639) (1099511627776) := by simp only [q11EdgeS005G021082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77124701639 : Int) * (77124701639 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5948219602904769286321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082P05AtanDown * q11EdgeS005G021082P05AtanDown) = N3.frac (5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P05AtanDown ^ 2) = (q11EdgeS005G021082P05AtanDown * q11EdgeS005G021082P05AtanDown) := pow_two q11EdgeS005G021082P05AtanDown
  have hBridge10 : (q11EdgeS005G021082P05AtanDown ^ 2) = N3.frac (5948219602904769286321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7446204674413837784078022479985757332086138617127295225997523998060239103790971906831300207292613903389535601 : Int) * (5948219602904769286321 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (44291660611589515056370638993754870939727701442482019023234433017562174407014404729148831897871305363056007544529402970576391813921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P05AtanP5 * (q11EdgeS005G021082P05AtanDown ^ 2)) = N3.frac (44291660611589515056370638993754870939727701442482019023234433017562174407014404729148831897871305363056007544529402970576391813921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44291660611589515056370638993754870939727701442482019023234433017562174407014404729148831897871305363056007544529402970576391813921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (44291660611589515056370638993754870939727701442482019023234433017562174407014404729148831897871305363056007544529402970576391813921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P05AtanP5 * (q11EdgeS005G021082P05AtanDown ^ 2)) = q11EdgeS005G021082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P05AtanDown ^ 2) 5 q11EdgeS005G021082P05AtanP5 q11EdgeS005G021082P05AtanP6 q11EdgeS005G021082P05AtanP5_exact hBridge19
def q11EdgeS005G021082P05AtanSeries : QI := ⟨((10827476295123694827161397552802426139899417447399515175502991819739736625220869018893185453333682061589024601947450738901874442101330116300118814671818956861601 : Rat) / (45045 * 2 ^ 520)), ((10827476295264337663359472092164037031672174873988547097931478232270950300162730638403439328051255879805786780213824384939463173686706196100877880810023593316191 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G021082P05AtanShifted : QI := ⟨((7869067033240078383101020026362325249293503162590398081842809986254463479565476593568899066803972538655184560396738881018790204573794806247748819795832388941292511071810069713 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1573813406650698225836525701452082026579099292936329559170312891207624325685757451411262118335648929854959117580392455011056031480224711131788154807572854714010354222269626531 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G021082P05AtanPositive : QI := ⟨((7869067033240078383101020026362325249293503162590398081842809986254463479565476593568899066803972538655184560396738881018790204573794806247748819795832388941292511071810069713 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1573813406650698225836525701452082026579099292936329559170312891207624325685757451411262118335648929854959117580392455011056031480224711131788154807572854714010354222269626531 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G021082P05AtanValue : QI := ⟨((-586784520053 : Rat) / 1099511627776), ((-586784520051 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f12d3e2be6eec442 : q11EdgeS005G021082P05AtanSeries.lo = N3.frac (10827476295123694827161397552802426139899417447399515175502991819739736625220869018893185453333682061589024601947450738901874442101330116300118814671818956861601) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f6cc2c215606b17f : q11EdgeS005G021082P05AtanSeries.hi = N3.frac (10827476295264337663359472092164037031672174873988547097931478232270950300162730638403439328051255879805786780213824384939463173686706196100877880810023593316191) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P05AtanSeries_exact : atser q11EdgeS005G021082P05AtanRatio = q11EdgeS005G021082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G021082P05AtanRatio q11EdgeS005G021082P05AtanDown q11EdgeS005G021082P05AtanUp q11EdgeS005G021082P05AtanH0 q11EdgeS005G021082P05AtanP6 q11EdgeS005G021082P05AtanSeries
    q11EdgeS005G021082P05AtanDown_exact q11EdgeS005G021082P05AtanUp_exact q11EdgeS005G021082P05AtanH0_exact q11EdgeS005G021082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P05AtanDown = N3.frac (77124701639) (1099511627776) := by simp only [q11EdgeS005G021082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G021082P05AtanUp = N3.frac (9640587705) (137438953472) := by simp only [q11EdgeS005G021082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G021082P05AtanH0 = N3.frac (8932864353115322988955160021186276018970891752845910510429304187462534509839869676695616688578211376061850625559407071696373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_835b73ed66297f7b
  have hBridge7 : q11EdgeS005G021082P05AtanP6 = N3.frac (44291660611589515056370638993754870939727701442482019023234433017562174407014404729148831897871305363056007544529402970576391813921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bf301541ac241032
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (77124701639 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G021082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (77124701639 : Int) * (8932864353115322988955160021186276018970891752845910510429304187462534509839869676695616688578211376061850625559407071696373 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (688944498015678025682284408983492456804630730264006577258154283260421298562141058481792828525703731495045856306454777874329449223455347 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G021082P05AtanDown * q11EdgeS005G021082P05AtanH0) = N3.frac (688944498015678025682284408983492456804630730264006577258154283260421298562141058481792828525703731495045856306454777874329449223455347) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (77124701639 : Int) * (44291660611589515056370638993754870939727701442482019023234433017562174407014404729148831897871305363056007544529402970576391813921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3415981109764689614263283798593123605529450525654695636789277855230813148273067713510794266548690545345155155118363210768504514505819131716519 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G021082P05AtanDown * q11EdgeS005G021082P05AtanP6) = N3.frac (3415981109764689614263283798593123605529450525654695636789277855230813148273067713510794266548690545345155155118363210768504514505819131716519) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3415981109764689614263283798593123605529450525654695636789277855230813148273067713510794266548690545345155155118363210768504514505819131716519 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3415981109764689614263283798593123605529450525654695636789277855230813148273067713510794266548690545345155155118363210768504514505819131716519 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G021082P05AtanDown * q11EdgeS005G021082P05AtanP6) / (13 : Rat)) = N3.frac (3415981109764689614263283798593123605529450525654695636789277855230813148273067713510794266548690545345155155118363210768504514505819131716519) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((688944498015678025682284408983492456804630730264006577258154283260421298562141058481792828525703731495045856306454777874329449223455347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3415981109764689614263283798593123605529450525654695636789277855230813148273067713510794266548690545345155155118363210768504514505819131716519 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10827476295123694827161397552802426139899417447399515175502991819739736625220869018893185453333682061589024601947450738901874442101330116300118814671818956861601 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G021082P05AtanDown * q11EdgeS005G021082P05AtanH0) - ((q11EdgeS005G021082P05AtanDown * q11EdgeS005G021082P05AtanP6) / (13 : Rat))) = N3.frac (10827476295123694827161397552802426139899417447399515175502991819739736625220869018893185453333682061589024601947450738901874442101330116300118814671818956861601) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((688944498015678025682284408983492456804630730264006577258154283260421298562141058481792828525703731495045856306454777874329449223455347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3415981109764689614263283798593123605529450525654695636789277855230813148273067713510794266548690545345155155118363210768504514505819131716519 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10827476295123718499910488222101452984456141697746101494595134606780499574916405768428302985692936691393291784372929980827099412358380742036404339998401752338271 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G021082P05AtanDown * q11EdgeS005G021082P05AtanH0) + ((q11EdgeS005G021082P05AtanDown * q11EdgeS005G021082P05AtanP6) / (13 : Rat))) = N3.frac (10827476295123718499910488222101452984456141697746101494595134606780499574916405768428302985692936691393291784372929980827099412358380742036404339998401752338271) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((9640587705 : Int) * 1099511627776 - (77124701639 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G021082P05AtanUp - q11EdgeS005G021082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((10827476295123718499910488222101452984456141697746101494595134606780499574916405768428302985692936691393291784372929980827099412358380742036404339998401752338271 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10827476295264337663359472092164037031672174873988547097931478232270950300162730638403439328051255879805786780213824384939463173686706196100877880810023593316191 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G021082P05AtanDown * q11EdgeS005G021082P05AtanH0) + ((q11EdgeS005G021082P05AtanDown * q11EdgeS005G021082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G021082P05AtanUp - q11EdgeS005G021082P05AtanDown)) = N3.frac (10827476295264337663359472092164037031672174873988547097931478232270950300162730638403439328051255879805786780213824384939463173686706196100877880810023593316191) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G021082P05AtanSeries.lo = N3.frac (10827476295123694827161397552802426139899417447399515175502991819739736625220869018893185453333682061589024601947450738901874442101330116300118814671818956861601) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f12d3e2be6eec442
  have hBridge52 : q11EdgeS005G021082P05AtanSeries.hi = N3.frac (10827476295264337663359472092164037031672174873988547097931478232270950300162730638403439328051255879805786780213824384939463173686706196100877880810023593316191) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f6cc2c215606b17f
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (10827476295123694827161397552802426139899417447399515175502991819739736625220869018893185453333682061589024601947450738901874442101330116300118814671818956861601 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10827476295123694827161397552802426139899417447399515175502991819739736625220869018893185453333682061589024601947450738901874442101330116300118814671818956861601 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G021082P05AtanDown * q11EdgeS005G021082P05AtanH0) - ((q11EdgeS005G021082P05AtanDown * q11EdgeS005G021082P05AtanP6) / (13 : Rat))) = q11EdgeS005G021082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (10827476295264337663359472092164037031672174873988547097931478232270950300162730638403439328051255879805786780213824384939463173686706196100877880810023593316191 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10827476295264337663359472092164037031672174873988547097931478232270950300162730638403439328051255879805786780213824384939463173686706196100877880810023593316191 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G021082P05AtanDown * q11EdgeS005G021082P05AtanH0) + ((q11EdgeS005G021082P05AtanDown * q11EdgeS005G021082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G021082P05AtanUp - q11EdgeS005G021082P05AtanDown)) = q11EdgeS005G021082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a4456613cbdca40c : q11EdgeS005G021082P05AtanShifted.lo = N3.frac (7869067033240078383101020026362325249293503162590398081842809986254463479565476593568899066803972538655184560396738881018790204573794806247748819795832388941292511071810069713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ad5457134d262032 : q11EdgeS005G021082P05AtanShifted.hi = N3.frac (1573813406650698225836525701452082026579099292936329559170312891207624325685757451411262118335648929854959117580392455011056031480224711131788154807572854714010354222269626531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P05AtanShifted_exact : atanS q11EdgeS005G021082P05AtanReduced = q11EdgeS005G021082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G021082P05AtanReduced q11EdgeS005G021082P05AtanRatio q11EdgeS005G021082P05AtanIndex q11EdgeS005G021082P05AtanSeries q11EdgeS005G021082P05AtanShifted
    q11EdgeS005G021082P05AtanIndex_exact q11EdgeS005G021082P05AtanRatio_exact q11EdgeS005G021082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G021082P05AtanSeries.lo = N3.frac (10827476295123694827161397552802426139899417447399515175502991819739736625220869018893185453333682061589024601947450738901874442101330116300118814671818956861601) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f12d3e2be6eec442
  have hBridge9 : q11EdgeS005G021082P05AtanSeries.hi = N3.frac (10827476295264337663359472092164037031672174873988547097931478232270950300162730638403439328051255879805786780213824384939463173686706196100877880810023593316191) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f6cc2c215606b17f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (10827476295123694827161397552802426139899417447399515175502991819739736625220869018893185453333682061589024601947450738901874442101330116300118814671818956861601 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (7869067033240078383101020026362325249293503162590398081842809986254463479565476593568899066803972538655184560396738881018790204573794806247748819795832388941292511071810069713 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G021082P05AtanSeries.lo) = N3.frac (7869067033240078383101020026362325249293503162590398081842809986254463479565476593568899066803972538655184560396738881018790204573794806247748819795832388941292511071810069713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (10827476295264337663359472092164037031672174873988547097931478232270950300162730638403439328051255879805786780213824384939463173686706196100877880810023593316191 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1573813406650698225836525701452082026579099292936329559170312891207624325685757451411262118335648929854959117580392455011056031480224711131788154807572854714010354222269626531 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G021082P05AtanSeries.hi) = N3.frac (1573813406650698225836525701452082026579099292936329559170312891207624325685757451411262118335648929854959117580392455011056031480224711131788154807572854714010354222269626531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G021082P05AtanShifted.lo = N3.frac (7869067033240078383101020026362325249293503162590398081842809986254463479565476593568899066803972538655184560396738881018790204573794806247748819795832388941292511071810069713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4456613cbdca40c
  have hBridge21 : q11EdgeS005G021082P05AtanShifted.hi = N3.frac (1573813406650698225836525701452082026579099292936329559170312891207624325685757451411262118335648929854959117580392455011056031480224711131788154807572854714010354222269626531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad5457134d262032
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (7869067033240078383101020026362325249293503162590398081842809986254463479565476593568899066803972538655184560396738881018790204573794806247748819795832388941292511071810069713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (7869067033240078383101020026362325249293503162590398081842809986254463479565476593568899066803972538655184560396738881018790204573794806247748819795832388941292511071810069713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G021082P05AtanSeries.lo) = q11EdgeS005G021082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1573813406650698225836525701452082026579099292936329559170312891207624325685757451411262118335648929854959117580392455011056031480224711131788154807572854714010354222269626531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1573813406650698225836525701452082026579099292936329559170312891207624325685757451411262118335648929854959117580392455011056031480224711131788154807572854714010354222269626531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G021082P05AtanSeries.hi) = q11EdgeS005G021082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G021082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_444635fbf7000a1b : q11EdgeS005G021082P05AtanPositive.lo = N3.frac (7869067033240078383101020026362325249293503162590398081842809986254463479565476593568899066803972538655184560396738881018790204573794806247748819795832388941292511071810069713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9b5406a321707df0 : q11EdgeS005G021082P05AtanPositive.hi = N3.frac (1573813406650698225836525701452082026579099292936329559170312891207624325685757451411262118335648929854959117580392455011056031480224711131788154807572854714010354222269626531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P05AtanPositive_exact : atanP q11EdgeS005G021082P05AtanMagnitude = q11EdgeS005G021082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G021082P05AtanMagnitude q11EdgeS005G021082P05AtanReduced q11EdgeS005G021082P05AtanShifted q11EdgeS005G021082P05AtanPositive
    q11EdgeS005G021082P05AtanReduced_exact q11EdgeS005G021082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P05AtanMagnitude = N3.frac (6930799529763946950107) (11729869676425000000000) := by simp only [q11EdgeS005G021082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (11729869676425000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (6930799529763946950107 : Int) * 1 ≤ (1 : Int) * 11729869676425000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G021082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082P05AtanShifted.lo = N3.frac (7869067033240078383101020026362325249293503162590398081842809986254463479565476593568899066803972538655184560396738881018790204573794806247748819795832388941292511071810069713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4456613cbdca40c
  have hBridge10 : q11EdgeS005G021082P05AtanShifted.hi = N3.frac (1573813406650698225836525701452082026579099292936329559170312891207624325685757451411262118335648929854959117580392455011056031480224711131788154807572854714010354222269626531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad5457134d262032
  have hBridge11 : q11EdgeS005G021082P05AtanPositive.lo = N3.frac (7869067033240078383101020026362325249293503162590398081842809986254463479565476593568899066803972538655184560396738881018790204573794806247748819795832388941292511071810069713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_444635fbf7000a1b
  have hBridge12 : q11EdgeS005G021082P05AtanPositive.hi = N3.frac (1573813406650698225836525701452082026579099292936329559170312891207624325685757451411262118335648929854959117580392455011056031480224711131788154807572854714010354222269626531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b5406a321707df0
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (7869067033240078383101020026362325249293503162590398081842809986254463479565476593568899066803972538655184560396738881018790204573794806247748819795832388941292511071810069713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (7869067033240078383101020026362325249293503162590398081842809986254463479565476593568899066803972538655184560396738881018790204573794806247748819795832388941292511071810069713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G021082P05AtanShifted.lo = q11EdgeS005G021082P05AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (1573813406650698225836525701452082026579099292936329559170312891207624325685757451411262118335648929854959117580392455011056031480224711131788154807572854714010354222269626531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1573813406650698225836525701452082026579099292936329559170312891207624325685757451411262118335648929854959117580392455011056031480224711131788154807572854714010354222269626531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G021082P05AtanShifted.hi = q11EdgeS005G021082P05AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G021082P05AtanValue_exact : atanI q11EdgeS005G021082P05AtanArgument = q11EdgeS005G021082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G021082P05AtanArgument q11EdgeS005G021082P05AtanMagnitude q11EdgeS005G021082P05AtanPositive q11EdgeS005G021082P05AtanValue
    q11EdgeS005G021082P05AtanMagnitude_exact q11EdgeS005G021082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P05AtanArgument = N3.frac (-6930799529763946950107) (11729869676425000000000) := by simp only [q11EdgeS005G021082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (11729869676425000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-6930799529763946950107 : Int) * 1 < (0 : Int) * 11729869676425000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G021082P05AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082P05AtanPositive.lo = N3.frac (7869067033240078383101020026362325249293503162590398081842809986254463479565476593568899066803972538655184560396738881018790204573794806247748819795832388941292511071810069713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_444635fbf7000a1b
  have hBridge10 : q11EdgeS005G021082P05AtanPositive.hi = N3.frac (1573813406650698225836525701452082026579099292936329559170312891207624325685757451411262118335648929854959117580392455011056031480224711131788154807572854714010354222269626531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b5406a321707df0
  have hBridge11 : (-q11EdgeS005G021082P05AtanPositive.hi) = N3.frac (-1573813406650698225836525701452082026579099292936329559170312891207624325685757451411262118335648929854959117580392455011056031480224711131788154807572854714010354222269626531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1573813406650698225836525701452082026579099292936329559170312891207624325685757451411262118335648929854959117580392455011056031480224711131788154807572854714010354222269626531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt13 : (-586784520053 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (-1573813406650698225836525701452082026579099292936329559170312891207624325685757451411262118335648929854959117580392455011056031480224711131788154807572854714010354222269626531 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1221238770344531535455059398378375058317369639627234481572985626208626024926460502035073790037689285275428671615430382269223210136061492294837809968136911353968423736593874944 rfl
  have hInt14 : (-1573813406650698225836525701452082026579099292936329559170312891207624325685757451411262118335648929854959117580392455011056031480224711131788154807572854714010354222269626531 : Int) * 1099511627776 < ((-586784520053 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1727758828309102675239823199493609017914603179652962587272511567309180912254510804459264236138717769901805142115088485702980616286126658306905860537131927046031576263406125055 rfl
  have hBridge15 : (rdn (-q11EdgeS005G021082P05AtanPositive.hi)) = N3.frac (-586784520053) 1099511627776 := root129_rdn_cert (-586784520053 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G021082P05AtanPositive.lo) = N3.frac (-7869067033240078383101020026362325249293503162590398081842809986254463479565476593568899066803972538655184560396738881018790204573794806247748819795832388941292511071810069713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (7869067033240078383101020026362325249293503162590398081842809986254463479565476593568899066803972538655184560396738881018790204573794806247748819795832388941292511071810069713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-586784520051 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-7869067033240078383101020026362325249293503162590398081842809986254463479565476593568899066803972538655184560396738881018790204573794806247748819795832388941292511071810069713 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6108676135589993192380796732779100611026262037595284449783219984079727174149860576996920909834067950719056609001076746130783641551433869516456443174467834075607823151332851711 rfl
  have hInt19 : (-7869067033240078383101020026362325249293503162590398081842809986254463479565476593568899066803972538655184560396738881018790204573794806247748819795832388941292511071810069713 : Int) * 1099511627776 ≤ (-586784520051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8636311857678177861093616256580819770133602058805700894444265983509307511754995955474769221047967325167112459651517593730235490559506883492261909351876357924392176848667148288 rfl
  have hBridge20 : (rup (-q11EdgeS005G021082P05AtanPositive.lo)) = N3.frac (-586784520051) 1099511627776 := root129_rup_cert (-586784520051 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G021082P05AtanValue.lo = N3.frac (-586784520053) (1099511627776) := by simp only [q11EdgeS005G021082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G021082P05AtanValue.hi = N3.frac (-586784520051) (1099511627776) := by simp only [q11EdgeS005G021082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-586784520053 : Int) * 1099511627776 = (-586784520053 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G021082P05AtanPositive.hi)) = q11EdgeS005G021082P05AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-586784520051 : Int) * 1099511627776 = (-586784520051 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G021082P05AtanPositive.lo)) = q11EdgeS005G021082P05AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G021082P05 : EV := ⟨⟨((29013519525 : Rat) / 1099511627776), ((29013519529 : Rat) / 1099511627776)⟩, ⟨((52023287381 : Rat) / 1099511627776), ((26011643691 : Rat) / 549755813888)⟩, ⟨((-586784520053 : Rat) / 1099511627776), ((-586784520051 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G021082P05AtU_exact : edge q11EdgeS005G021082P05U q11EdgeS005G021082Y = q11EdgeS005G021082P05 := by
  refine q11Edge082_exact q11EdgeS005G021082P05U q11EdgeS005G021082Y q11EdgeS005G021082P05LogArgument q11EdgeS005G021082P05AtanArgument q11EdgeS005G021082P05LogValue q11EdgeS005G021082P05AtanValue q11EdgeS005G021082P05
    q11EdgeS005G021082P05LogArgument_exact q11EdgeS005G021082P05AtanArgument_exact q11EdgeS005G021082P05LogValue_exact q11EdgeS005G021082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P05U = N3.frac (-6930799529763946950107) (12994829818341735222500) := by simp only [q11EdgeS005G021082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (12994829818341735222500 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-6930799529763946950107 : Int) * 1 < (0 : Int) * 12994829818341735222500 := by decide +kernel
  have hBridge19 : q11EdgeS005G021082P05U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (5197931927336694089 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 5197931927336694089 ≤ (4691947870570000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G021082P05LogValue.lo = N3.frac (52023287381) (549755813888) := by simp only [q11EdgeS005G021082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G021082P05LogValue.hi = N3.frac (26011643691) (274877906944) := by simp only [q11EdgeS005G021082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (52023287381 : Int) * (1099511627776 : Int) = (52023287381 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P05LogValue.lo) = N3.frac (52023287381) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (26011643691 : Int) * (549755813888 : Int) = (26011643691 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P05LogValue.hi) = N3.frac (26011643691) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G021082P05AtanValue.lo = N3.frac (-586784520053) (1099511627776) := by simp only [q11EdgeS005G021082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G021082P05AtanValue.hi = N3.frac (-586784520051) (1099511627776) := by simp only [q11EdgeS005G021082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((26011643691 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-523744170197 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P05LogValue.hi) - (1 : Rat)) = N3.frac (-523744170197) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12994829818341735222500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (7143983243118511837763684270080000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-6930799529763946950107 : Int) * (-523744170197 : Int) * (7143983243118511837763684270080000 : Int) = (3629965848517976198671319675361079 : Int) * 12994829818341735222500 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P05LogValue.hi) - (1 : Rat))) = N3.frac (3629965848517976198671319675361079) (7143983243118511837763684270080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (4691947870570000000 : Int) * (-586784520053 : Int) * (44649895269490698986023026688 : Int) = (-21509081088641506355782890625 : Int) * 5197931927336694089 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G021082Y * q11EdgeS005G021082P05AtanValue.lo) = N3.frac (-21509081088641506355782890625) (44649895269490698986023026688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (7143983243118511837763684270080000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (7143983243118511837763684270080000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((3629965848517976198671319675361079 : Int) * 44649895269490698986023026688 + (-21509081088641506355782890625 : Int) * 7143983243118511837763684270080000) * (7143983243118511837763684270080000 : Int) = (188512874335335181746057175361079 : Int) * 7143983243118511837763684270080000 * 44649895269490698986023026688 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P05AtanValue.lo)) = N3.frac (188512874335335181746057175361079) (7143983243118511837763684270080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((52023287381 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1047488340395 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1047488340395) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12994829818341735222500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2857593297247404735105473708032000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-6930799529763946950107 : Int) * (-1047488340395 : Int) * (2857593297247404735105473708032000 : Int) = (1451986339408576639374480659534453 : Int) * 12994829818341735222500 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P05LogValue.lo) - (1 : Rat))) = N3.frac (1451986339408576639374480659534453) (2857593297247404735105473708032000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (4691947870570000000 : Int) * (-586784520051 : Int) * (44649895269490698986023026688 : Int) = (-21509081088568194670305234375 : Int) * 5197931927336694089 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G021082Y * q11EdgeS005G021082P05AtanValue.hi) = N3.frac (-21509081088568194670305234375) (44649895269490698986023026688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2857593297247404735105473708032000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (2857593297247404735105473708032000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1451986339408576639374480659534453 : Int) * 44649895269490698986023026688 + (-21509081088568194670305234375 : Int) * 2857593297247404735105473708032000) * (2857593297247404735105473708032000 : Int) = (75405149740212180474945659534453 : Int) * 2857593297247404735105473708032000 * 44649895269490698986023026688 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P05AtanValue.hi)) = N3.frac (75405149740212180474945659534453) (2857593297247404735105473708032000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (7143983243118511837763684270080000 : Nat) := by decide +kernel
  have hInt79 : (29013519525 : Int) * 7143983243118511837763684270080000 ≤ (188512874335335181746057175361079 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (188512874335335181746057175361079 : Int) * 1099511627776 < ((29013519525 : Int)+1) * 7143983243118511837763684270080000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P05AtanValue.lo))) = N3.frac (29013519525) 1099511627776 := root129_rdn_cert (29013519525 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2857593297247404735105473708032000 : Nat) := by decide +kernel
  have hInt83 : ((29013519529 : Int)-1) * 2857593297247404735105473708032000 < (75405149740212180474945659534453 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (75405149740212180474945659534453 : Int) * 1099511627776 ≤ (29013519529 : Int) * 2857593297247404735105473708032000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P05AtanValue.hi))) = N3.frac (29013519529) 1099511627776 := root129_rup_cert (29013519529 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G021082P05.g.lo = N3.frac (29013519525) (1099511627776) := by simp only [q11EdgeS005G021082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (29013519525 : Int) * 1099511627776 = (29013519525 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P05AtanValue.lo))) = q11EdgeS005G021082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G021082P05.g.hi = N3.frac (29013519529) (1099511627776) := by simp only [q11EdgeS005G021082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (29013519529 : Int) * 1099511627776 = (29013519529 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P05AtanValue.hi))) = q11EdgeS005G021082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G021082P05.l.lo = N3.frac (52023287381) (1099511627776) := by simp only [q11EdgeS005G021082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (52023287381 : Int) * 1099511627776 = (52023287381 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P05LogValue.lo) = q11EdgeS005G021082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G021082P05.l.hi = N3.frac (26011643691) (549755813888) := by simp only [q11EdgeS005G021082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (26011643691 : Int) * 549755813888 = (26011643691 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P05LogValue.hi) = q11EdgeS005G021082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G021082P05.a.lo = N3.frac (-586784520053) (1099511627776) := by simp only [q11EdgeS005G021082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-586784520053 : Int) * 1099511627776 = (-586784520053 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G021082P05AtanValue.lo = q11EdgeS005G021082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G021082P05.a.hi = N3.frac (-586784520051) (1099511627776) := by simp only [q11EdgeS005G021082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-586784520051 : Int) * 1099511627776 = (-586784520051 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G021082P05AtanValue.hi = q11EdgeS005G021082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G021082P05_exact : edge (q11EdgeS005G021082X - pinnedEdge 5) q11EdgeS005G021082Y = q11EdgeS005G021082P05 := by
  rw [q11EdgeS005G021082P05U_exact]
  exact q11EdgeS005G021082P05AtU_exact

end Li2Lean.P0.Q11Data
end
