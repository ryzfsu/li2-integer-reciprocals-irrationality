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

def q11EdgeS005G021082P00U : Rat := ((2381938213399275127911 : Rat) / 25989659636683470445000)
def q11EdgeS005G021082P00LogArgument : Rat := ((556033000156110667541625268153854345411223921 : Rat) / 675462408030653980970098047889188498025000000)
def q11EdgeS005G021082P00AtanArgument : Rat := ((2381938213399275127911 : Rat) / 23459739352850000000000)
theorem q11EdgeS005G021082P00U_exact : q11EdgeS005G021082X - pinnedEdge 0 = q11EdgeS005G021082P00U := by
  have hBridge1 : q11EdgeS005G021082X = N3.frac (8879353122570142739161) (25989659636683470445000) := by simp only [q11EdgeS005G021082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((8879353122570142739161 : Int) * 32 - (8 : Int) * 25989659636683470445000) * (25989659636683470445000 : Int) = (2381938213399275127911 : Int) * 25989659636683470445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G021082X - pinnedEdge 0) = N3.frac (2381938213399275127911) (25989659636683470445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G021082P00U = N3.frac (2381938213399275127911) (25989659636683470445000) := by simp only [q11EdgeS005G021082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2381938213399275127911 : Int) * 25989659636683470445000 = (2381938213399275127911 : Int) * 25989659636683470445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G021082X - pinnedEdge 0) = q11EdgeS005G021082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G021082P00LogArgument_exact : q11EdgeS005G021082P00U ^ 2 + q11EdgeS005G021082Y ^ 2 = q11EdgeS005G021082P00LogArgument := by
  have hBridge1 : q11EdgeS005G021082P00U = N3.frac (2381938213399275127911) (25989659636683470445000) := by simp only [q11EdgeS005G021082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2381938213399275127911 : Int) * (2381938213399275127911 : Int) * (675462408030653980970098047889188498025000000 : Int) = (5673629652451730738502768153854345411223921 : Int) * 25989659636683470445000 * 25989659636683470445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P00U * q11EdgeS005G021082P00U) = N3.frac (5673629652451730738502768153854345411223921) (675462408030653980970098047889188498025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P00U ^ 2) = (q11EdgeS005G021082P00U * q11EdgeS005G021082P00U) := pow_two q11EdgeS005G021082P00U
  have hBridge8 : (q11EdgeS005G021082P00U ^ 2) = N3.frac (5673629652451730738502768153854345411223921) (675462408030653980970098047889188498025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((5673629652451730738502768153854345411223921 : Int) * 27018496321226159238803921915567539921 + (22014374820146357472124900000000000000 : Int) * 675462408030653980970098047889188498025000000) * (675462408030653980970098047889188498025000000 : Int) = (556033000156110667541625268153854345411223921 : Int) * 675462408030653980970098047889188498025000000 * 27018496321226159238803921915567539921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G021082P00U ^ 2) + (q11EdgeS005G021082Y ^ 2)) = N3.frac (556033000156110667541625268153854345411223921) (675462408030653980970098047889188498025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G021082P00LogArgument = N3.frac (556033000156110667541625268153854345411223921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (556033000156110667541625268153854345411223921 : Int) * 675462408030653980970098047889188498025000000 = (556033000156110667541625268153854345411223921 : Int) * 675462408030653980970098047889188498025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G021082P00U ^ 2) + (q11EdgeS005G021082Y ^ 2)) = q11EdgeS005G021082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G021082P00AtanArgument_exact : q11EdgeS005G021082P00U / q11EdgeS005G021082Y = q11EdgeS005G021082P00AtanArgument := by
  have hBridge1 : q11EdgeS005G021082P00U = N3.frac (2381938213399275127911) (25989659636683470445000) := by simp only [q11EdgeS005G021082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082Y = N3.frac (4691947870570000000) (5197931927336694089) := by simp only [q11EdgeS005G021082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4691947870570000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2381938213399275127911 : Int) * 5197931927336694089 * (23459739352850000000000 : Int) = (2381938213399275127911 : Int) * 25989659636683470445000 * (4691947870570000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P00U / q11EdgeS005G021082Y) = N3.frac (2381938213399275127911) (23459739352850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G021082P00AtanArgument = N3.frac (2381938213399275127911) (23459739352850000000000) := by simp only [q11EdgeS005G021082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2381938213399275127911 : Int) * 23459739352850000000000 = (2381938213399275127911 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G021082P00U / q11EdgeS005G021082Y) = q11EdgeS005G021082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G021082P00LogK : Int := 0
def q11EdgeS005G021082P00LogDown : Rat := ((905105512653 : Rat) / 1099511627776)
def q11EdgeS005G021082P00LogUp : Rat := ((452552756327 : Rat) / 549755813888)
def q11EdgeS005G021082P00LogY : Rat := ((-194406115123 : Rat) / 2004617140429)
theorem q11EdgeS005G021082P00LogK_exact : logRed q11EdgeS005G021082P00LogArgument = q11EdgeS005G021082P00LogK := by
  have hBridge1 : q11EdgeS005G021082P00LogArgument = N3.frac (556033000156110667541625268153854345411223921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (675462408030653980970098047889188498025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (171781258021811037169041207510447324538414481 : Int) * 556033000156110667541625268153854345411223921 + (-141408385030546086803693631798222922804660120 : Int) * 675462408030653980970098047889188498025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G021082P00LogArgument.num = (556033000156110667541625268153854345411223921 : Int) ∧ q11EdgeS005G021082P00LogArgument.den = (675462408030653980970098047889188498025000000 : Nat) := N3.canonical hInt2 (171781258021811037169041207510447324538414481) (-141408385030546086803693631798222922804660120) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 556033000156110667541625268153854345411223921 := by decide +kernel
  have hInt6 : (556033000156110667541625268153854345411223921 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 556033000156110667541625268153854345411223921 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (556033000156110667541625268153854345411223921 : Int) * 1 * (675462408030653980970098047889188498025000000 : Int) = (556033000156110667541625268153854345411223921 : Int) * 675462408030653980970098047889188498025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082P00LogArgument / pow2z (0 : Int)) = N3.frac (556033000156110667541625268153854345411223921) (675462408030653980970098047889188498025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (556033000156110667541625268153854345411223921 : Int) * 3 ≤ (4 : Int) * 675462408030653980970098047889188498025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G021082P00LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (675462408030653980970098047889188498025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 675462408030653980970098047889188498025000000 ≤ (556033000156110667541625268153854345411223921 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G021082P00LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 148 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G021082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G021082P00LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 556033000156110667541625268153854345411223921 : Int) - (Nat.log2 675462408030653980970098047889188498025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G021082P00LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G021082P00LogDown_exact : rdn (q11EdgeS005G021082P00LogArgument / pow2z q11EdgeS005G021082P00LogK) = q11EdgeS005G021082P00LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G021082P00LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G021082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G021082P00LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P00LogArgument = N3.frac (556033000156110667541625268153854345411223921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (556033000156110667541625268153854345411223921 : Int) * 1 * (675462408030653980970098047889188498025000000 : Int) = (556033000156110667541625268153854345411223921 : Int) * 675462408030653980970098047889188498025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P00LogArgument / pow2z q11EdgeS005G021082P00LogK) = N3.frac (556033000156110667541625268153854345411223921) (675462408030653980970098047889188498025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (675462408030653980970098047889188498025000000 : Nat) := by decide +kernel
  have hInt17 : (905105512653 : Int) * 675462408030653980970098047889188498025000000 ≤ (556033000156110667541625268153854345411223921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (556033000156110667541625268153854345411223921 : Int) * 1099511627776 < ((905105512653 : Int)+1) * 675462408030653980970098047889188498025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G021082P00LogArgument / pow2z q11EdgeS005G021082P00LogK)) = N3.frac (905105512653) 1099511627776 := root129_rdn_cert (905105512653 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G021082P00LogDown = N3.frac (905105512653) (1099511627776) := by simp only [q11EdgeS005G021082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (905105512653 : Int) * 1099511627776 = (905105512653 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G021082P00LogArgument / pow2z q11EdgeS005G021082P00LogK)) = q11EdgeS005G021082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G021082P00LogUp_exact : rup (q11EdgeS005G021082P00LogArgument / pow2z q11EdgeS005G021082P00LogK) = q11EdgeS005G021082P00LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G021082P00LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G021082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G021082P00LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P00LogArgument = N3.frac (556033000156110667541625268153854345411223921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (556033000156110667541625268153854345411223921 : Int) * 1 * (675462408030653980970098047889188498025000000 : Int) = (556033000156110667541625268153854345411223921 : Int) * 675462408030653980970098047889188498025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P00LogArgument / pow2z q11EdgeS005G021082P00LogK) = N3.frac (556033000156110667541625268153854345411223921) (675462408030653980970098047889188498025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (675462408030653980970098047889188498025000000 : Nat) := by decide +kernel
  have hInt17 : ((905105512654 : Int)-1) * 675462408030653980970098047889188498025000000 < (556033000156110667541625268153854345411223921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (556033000156110667541625268153854345411223921 : Int) * 1099511627776 ≤ (905105512654 : Int) * 675462408030653980970098047889188498025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G021082P00LogArgument / pow2z q11EdgeS005G021082P00LogK)) = N3.frac (905105512654) 1099511627776 := root129_rup_cert (905105512654 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G021082P00LogUp = N3.frac (452552756327) (549755813888) := by simp only [q11EdgeS005G021082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (905105512654 : Int) * 549755813888 = (452552756327 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G021082P00LogArgument / pow2z q11EdgeS005G021082P00LogK)) = q11EdgeS005G021082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G021082P00LogY_exact : logCoordinate q11EdgeS005G021082P00LogDown = q11EdgeS005G021082P00LogY := by
  have hBridge1 : q11EdgeS005G021082P00LogDown = N3.frac (905105512653) (1099511627776) := by simp only [q11EdgeS005G021082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((905105512653 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-194406115123 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G021082P00LogDown - (1 : Rat)) = N3.frac (-194406115123) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((905105512653 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2004617140429 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G021082P00LogDown + (1 : Rat)) = N3.frac (2004617140429) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2004617140429 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2004617140429 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-194406115123 : Int) * 1099511627776 * (2004617140429 : Int) = (-194406115123 : Int) * 1099511627776 * (2004617140429 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G021082P00LogDown - (1 : Rat)) / (q11EdgeS005G021082P00LogDown + (1 : Rat))) = N3.frac (-194406115123) (2004617140429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G021082P00LogDown = ((q11EdgeS005G021082P00LogDown - (1 : Rat)) / (q11EdgeS005G021082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G021082P00LogDown = N3.frac (-194406115123) (2004617140429) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G021082P00LogY = N3.frac (-194406115123) (2004617140429) := by simp only [q11EdgeS005G021082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2004617140429 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2004617140429 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-194406115123 : Int) * 2004617140429 = (-194406115123 : Int) * 2004617140429 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G021082P00LogDown = q11EdgeS005G021082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G021082P00LogH0 : Rat := ((331125049978920949571239317789177827833476028078246909086945527876818941594608989348930011578125779385202473496444694800269028 : Rat) / 330084360954558615144299696831025690911021120156430581972288969171980361160840108352128833918316941770933221331792563211503315)
def q11EdgeS005G021082P00LogH1 : Rat := ((27536017618933873410413993172667189767521434929184995749807152300241229524621005815240753517450985897 : Rat) / 82141394114711075614204901211605874516960454777724643607169906218533229077758933189728672858589954715)
def q11EdgeS005G021082P00LogH2 : Rat := ((4115838335122361248017928257942753192632906270488466772023045779325205801248 : Rat) / 20440861262243055413760081182402039021862329626409671464834009600291629390115)
def q11EdgeS005G021082P00LogH3 : Rat := ((146405645128823168645143195895689113247947275771005 : Rat) / 1017340437535714763617516290325370534392601374569903)
def q11EdgeS005G021082P00LogH4 : Rat := ((4049412028644918757553692 : Rat) / 36166408917315669956736369)
def q11EdgeS005G021082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G021082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G021082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G021082P00LogP1 : Rat := ((37793737597217129305129 : Rat) / 4018489879701741106304041)
def q11EdgeS005G021082P00LogP2 : Rat := ((1428366601567303590374375889605171802385706641 : Rat) / 16148260913265313708214544290878897371311132929681)
def q11EdgeS005G021082P00LogP3 : Rat := ((53983312532263461077112917195285478123345957540990954664401970661689 : Rat) / 64891623054739858456381210102863615942420094052094195126457173334259140921)
def q11EdgeS005G021082P00LogP4 : Rat := ((2040231148472928203558120577515038631294503570414622150650277779637922468103443776911502881 : Rat) / 260766330522892303537158416544780554022096681834046487641809226090581679611933121237233882090761761)
def q11EdgeS005G021082P00LogP5 : Rat := ((77107960663054789755066679375395949338823536888190408847581537748787217799515767447352424389196230871278611576649 : Rat) / 1047886860173201952839046656606430764796892444941049466578695140228509083050286058260726456883545846891851496291404962576201)
def q11EdgeS005G021082P00LogP6 : Rat := ((2914198031956033254355677334153819183488043556058898281704526688178732007466150120132598078765588141288934219670265341747850692492332721 : Rat) / 4210922742678445519046154964382283450386277296769445018920423311364714682105977078976503332434013511023959153894941571032968322285725955244936728241)
theorem q11EdgeS005G021082P00LogH6_exact : hsum (q11EdgeS005G021082P00LogY ^ 2) 6 0 = q11EdgeS005G021082P00LogH6 := by
  have hBridge1 : q11EdgeS005G021082P00LogY = N3.frac (-194406115123) (2004617140429) := by simp only [q11EdgeS005G021082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2004617140429 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2004617140429 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4018489879701741106304041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-194406115123 : Int) * (-194406115123 : Int) * (4018489879701741106304041 : Int) = (37793737597217129305129 : Int) * 2004617140429 * 2004617140429 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P00LogY * q11EdgeS005G021082P00LogY) = N3.frac (37793737597217129305129) (4018489879701741106304041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P00LogY ^ 2) = (q11EdgeS005G021082P00LogY * q11EdgeS005G021082P00LogY) := pow_two q11EdgeS005G021082P00LogY
  have hBridge8 : (q11EdgeS005G021082P00LogY ^ 2) = N3.frac (37793737597217129305129) (4018489879701741106304041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G021082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G021082P00LogH5_exact : hsum (q11EdgeS005G021082P00LogY ^ 2) 5 1 = q11EdgeS005G021082P00LogH5 := by
  have hBridge1 : q11EdgeS005G021082P00LogY = N3.frac (-194406115123) (2004617140429) := by simp only [q11EdgeS005G021082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2004617140429 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2004617140429 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4018489879701741106304041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-194406115123 : Int) * (-194406115123 : Int) * (4018489879701741106304041 : Int) = (37793737597217129305129 : Int) * 2004617140429 * 2004617140429 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P00LogY * q11EdgeS005G021082P00LogY) = N3.frac (37793737597217129305129) (4018489879701741106304041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P00LogY ^ 2) = (q11EdgeS005G021082P00LogY * q11EdgeS005G021082P00LogY) := pow_two q11EdgeS005G021082P00LogY
  have hBridge8 : (q11EdgeS005G021082P00LogY ^ 2) = N3.frac (37793737597217129305129) (4018489879701741106304041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4018489879701741106304041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (37793737597217129305129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4018489879701741106304041 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P00LogY ^ 2) * q11EdgeS005G021082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G021082P00LogY ^ 2) * q11EdgeS005G021082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G021082P00LogY ^ 2) * q11EdgeS005G021082P00LogH6)) = q11EdgeS005G021082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P00LogY ^ 2) 5 0 q11EdgeS005G021082P00LogH6 q11EdgeS005G021082P00LogH5 q11EdgeS005G021082P00LogH6_exact hBridge32
theorem q11EdgeS005G021082P00LogH4_exact : hsum (q11EdgeS005G021082P00LogY ^ 2) 4 2 = q11EdgeS005G021082P00LogH4 := by
  have hBridge1 : q11EdgeS005G021082P00LogY = N3.frac (-194406115123) (2004617140429) := by simp only [q11EdgeS005G021082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2004617140429 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2004617140429 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4018489879701741106304041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-194406115123 : Int) * (-194406115123 : Int) * (4018489879701741106304041 : Int) = (37793737597217129305129 : Int) * 2004617140429 * 2004617140429 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P00LogY * q11EdgeS005G021082P00LogY) = N3.frac (37793737597217129305129) (4018489879701741106304041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P00LogY ^ 2) = (q11EdgeS005G021082P00LogY * q11EdgeS005G021082P00LogY) := pow_two q11EdgeS005G021082P00LogY
  have hBridge8 : (q11EdgeS005G021082P00LogY ^ 2) = N3.frac (37793737597217129305129) (4018489879701741106304041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P00LogH4 = N3.frac (4049412028644918757553692) (36166408917315669956736369) := by simp only [q11EdgeS005G021082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4018489879701741106304041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4018489879701741106304041 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (37793737597217129305129 : Int) * (1 : Int) * (4018489879701741106304041 : Int) = (3435794327019739027739 : Int) * 4018489879701741106304041 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P00LogY ^ 2) * q11EdgeS005G021082P00LogH5) = N3.frac (3435794327019739027739) (4018489879701741106304041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4018489879701741106304041 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (36166408917315669956736369 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4018489879701741106304041 + (3435794327019739027739 : Int) * 9) * (36166408917315669956736369 : Int) = (4049412028644918757553692 : Int) * 9 * 4018489879701741106304041 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G021082P00LogY ^ 2) * q11EdgeS005G021082P00LogH5)) = N3.frac (4049412028644918757553692) (36166408917315669956736369) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36166408917315669956736369 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (36166408917315669956736369 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4049412028644918757553692 : Int) * 36166408917315669956736369 = (4049412028644918757553692 : Int) * 36166408917315669956736369 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G021082P00LogY ^ 2) * q11EdgeS005G021082P00LogH5)) = q11EdgeS005G021082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P00LogY ^ 2) 4 1 q11EdgeS005G021082P00LogH5 q11EdgeS005G021082P00LogH4 q11EdgeS005G021082P00LogH5_exact hBridge32
theorem q11EdgeS005G021082P00LogH3_exact : hsum (q11EdgeS005G021082P00LogY ^ 2) 3 3 = q11EdgeS005G021082P00LogH3 := by
  have hBridge1 : q11EdgeS005G021082P00LogY = N3.frac (-194406115123) (2004617140429) := by simp only [q11EdgeS005G021082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2004617140429 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2004617140429 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4018489879701741106304041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-194406115123 : Int) * (-194406115123 : Int) * (4018489879701741106304041 : Int) = (37793737597217129305129 : Int) * 2004617140429 * 2004617140429 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P00LogY * q11EdgeS005G021082P00LogY) = N3.frac (37793737597217129305129) (4018489879701741106304041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P00LogY ^ 2) = (q11EdgeS005G021082P00LogY * q11EdgeS005G021082P00LogY) := pow_two q11EdgeS005G021082P00LogY
  have hBridge8 : (q11EdgeS005G021082P00LogY ^ 2) = N3.frac (37793737597217129305129) (4018489879701741106304041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P00LogH3 = N3.frac (146405645128823168645143195895689113247947275771005) (1017340437535714763617516290325370534392601374569903) := by simp only [q11EdgeS005G021082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P00LogH4 = N3.frac (4049412028644918757553692) (36166408917315669956736369) := by simp only [q11EdgeS005G021082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4018489879701741106304041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (36166408917315669956736369 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (145334348219387823373930898617910076341800196367129 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (37793737597217129305129 : Int) * (4049412028644918757553692 : Int) * (145334348219387823373930898617910076341800196367129 : Int) = (153042415633620753030328182539862415163868486268 : Int) * 4018489879701741106304041 * 36166408917315669956736369 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P00LogY ^ 2) * q11EdgeS005G021082P00LogH4) = N3.frac (153042415633620753030328182539862415163868486268) (145334348219387823373930898617910076341800196367129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (145334348219387823373930898617910076341800196367129 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1017340437535714763617516290325370534392601374569903 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 145334348219387823373930898617910076341800196367129 + (153042415633620753030328182539862415163868486268 : Int) * 7) * (1017340437535714763617516290325370534392601374569903 : Int) = (146405645128823168645143195895689113247947275771005 : Int) * 7 * 145334348219387823373930898617910076341800196367129 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G021082P00LogY ^ 2) * q11EdgeS005G021082P00LogH4)) = N3.frac (146405645128823168645143195895689113247947275771005) (1017340437535714763617516290325370534392601374569903) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1017340437535714763617516290325370534392601374569903 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1017340437535714763617516290325370534392601374569903 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (146405645128823168645143195895689113247947275771005 : Int) * 1017340437535714763617516290325370534392601374569903 = (146405645128823168645143195895689113247947275771005 : Int) * 1017340437535714763617516290325370534392601374569903 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G021082P00LogY ^ 2) * q11EdgeS005G021082P00LogH4)) = q11EdgeS005G021082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P00LogY ^ 2) 3 2 q11EdgeS005G021082P00LogH4 q11EdgeS005G021082P00LogH3 q11EdgeS005G021082P00LogH4_exact hBridge32
theorem q11EdgeS005G021082P00LogH2_exact : hsum (q11EdgeS005G021082P00LogY ^ 2) 2 4 = q11EdgeS005G021082P00LogH2 := by
  have hBridge1 : q11EdgeS005G021082P00LogY = N3.frac (-194406115123) (2004617140429) := by simp only [q11EdgeS005G021082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2004617140429 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2004617140429 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4018489879701741106304041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-194406115123 : Int) * (-194406115123 : Int) * (4018489879701741106304041 : Int) = (37793737597217129305129 : Int) * 2004617140429 * 2004617140429 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P00LogY * q11EdgeS005G021082P00LogY) = N3.frac (37793737597217129305129) (4018489879701741106304041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P00LogY ^ 2) = (q11EdgeS005G021082P00LogY * q11EdgeS005G021082P00LogY) := pow_two q11EdgeS005G021082P00LogY
  have hBridge8 : (q11EdgeS005G021082P00LogY ^ 2) = N3.frac (37793737597217129305129) (4018489879701741106304041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P00LogH2 = N3.frac (4115838335122361248017928257942753192632906270488466772023045779325205801248) (20440861262243055413760081182402039021862329626409671464834009600291629390115) := by simp only [q11EdgeS005G021082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P00LogH3 = N3.frac (146405645128823168645143195895689113247947275771005) (1017340437535714763617516290325370534392601374569903) := by simp only [q11EdgeS005G021082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4018489879701741106304041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1017340437535714763617516290325370534392601374569903 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4088172252448611082752016236480407804372465925281934292966801920058325878023 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (37793737597217129305129 : Int) * (146405645128823168645143195895689113247947275771005 : Int) * (4088172252448611082752016236480407804372465925281934292966801920058325878023 : Int) = (5533216534750033053182404292469077652088069041306495811248771853375984645 : Int) * 4018489879701741106304041 * 1017340437535714763617516290325370534392601374569903 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P00LogY ^ 2) * q11EdgeS005G021082P00LogH3) = N3.frac (5533216534750033053182404292469077652088069041306495811248771853375984645) (4088172252448611082752016236480407804372465925281934292966801920058325878023) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4088172252448611082752016236480407804372465925281934292966801920058325878023 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (20440861262243055413760081182402039021862329626409671464834009600291629390115 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4088172252448611082752016236480407804372465925281934292966801920058325878023 + (5533216534750033053182404292469077652088069041306495811248771853375984645 : Int) * 5) * (20440861262243055413760081182402039021862329626409671464834009600291629390115 : Int) = (4115838335122361248017928257942753192632906270488466772023045779325205801248 : Int) * 5 * 4088172252448611082752016236480407804372465925281934292966801920058325878023 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G021082P00LogY ^ 2) * q11EdgeS005G021082P00LogH3)) = N3.frac (4115838335122361248017928257942753192632906270488466772023045779325205801248) (20440861262243055413760081182402039021862329626409671464834009600291629390115) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20440861262243055413760081182402039021862329626409671464834009600291629390115 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (20440861262243055413760081182402039021862329626409671464834009600291629390115 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4115838335122361248017928257942753192632906270488466772023045779325205801248 : Int) * 20440861262243055413760081182402039021862329626409671464834009600291629390115 = (4115838335122361248017928257942753192632906270488466772023045779325205801248 : Int) * 20440861262243055413760081182402039021862329626409671464834009600291629390115 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G021082P00LogY ^ 2) * q11EdgeS005G021082P00LogH3)) = q11EdgeS005G021082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P00LogY ^ 2) 2 3 q11EdgeS005G021082P00LogH3 q11EdgeS005G021082P00LogH2 q11EdgeS005G021082P00LogH3_exact hBridge32
theorem q11EdgeS005G021082P00LogH1_exact : hsum (q11EdgeS005G021082P00LogY ^ 2) 1 5 = q11EdgeS005G021082P00LogH1 := by
  have hBridge1 : q11EdgeS005G021082P00LogY = N3.frac (-194406115123) (2004617140429) := by simp only [q11EdgeS005G021082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2004617140429 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2004617140429 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4018489879701741106304041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-194406115123 : Int) * (-194406115123 : Int) * (4018489879701741106304041 : Int) = (37793737597217129305129 : Int) * 2004617140429 * 2004617140429 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P00LogY * q11EdgeS005G021082P00LogY) = N3.frac (37793737597217129305129) (4018489879701741106304041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P00LogY ^ 2) = (q11EdgeS005G021082P00LogY * q11EdgeS005G021082P00LogY) := pow_two q11EdgeS005G021082P00LogY
  have hBridge8 : (q11EdgeS005G021082P00LogY ^ 2) = N3.frac (37793737597217129305129) (4018489879701741106304041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P00LogH1 = N3.frac (27536017618933873410413993172667189767521434929184995749807152300241229524621005815240753517450985897) (82141394114711075614204901211605874516960454777724643607169906218533229077758933189728672858589954715) := by simp only [q11EdgeS005G021082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P00LogH2 = N3.frac (4115838335122361248017928257942753192632906270488466772023045779325205801248) (20440861262243055413760081182402039021862329626409671464834009600291629390115) := by simp only [q11EdgeS005G021082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4018489879701741106304041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (20440861262243055413760081182402039021862329626409671464834009600291629390115 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (82141394114711075614204901211605874516960454777724643607169906218533229077758933189728672858589954715 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (37793737597217129305129 : Int) * (4115838335122361248017928257942753192632906270488466772023045779325205801248 : Int) * (82141394114711075614204901211605874516960454777724643607169906218533229077758933189728672858589954715 : Int) = (155552914030181539012359435465231595201283336610114547417183560730153165368028085331195897921000992 : Int) * 4018489879701741106304041 * 20440861262243055413760081182402039021862329626409671464834009600291629390115 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P00LogY ^ 2) * q11EdgeS005G021082P00LogH2) = N3.frac (155552914030181539012359435465231595201283336610114547417183560730153165368028085331195897921000992) (82141394114711075614204901211605874516960454777724643607169906218533229077758933189728672858589954715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (82141394114711075614204901211605874516960454777724643607169906218533229077758933189728672858589954715 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (82141394114711075614204901211605874516960454777724643607169906218533229077758933189728672858589954715 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 82141394114711075614204901211605874516960454777724643607169906218533229077758933189728672858589954715 + (155552914030181539012359435465231595201283336610114547417183560730153165368028085331195897921000992 : Int) * 3) * (82141394114711075614204901211605874516960454777724643607169906218533229077758933189728672858589954715 : Int) = (27536017618933873410413993172667189767521434929184995749807152300241229524621005815240753517450985897 : Int) * 3 * 82141394114711075614204901211605874516960454777724643607169906218533229077758933189728672858589954715 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G021082P00LogY ^ 2) * q11EdgeS005G021082P00LogH2)) = N3.frac (27536017618933873410413993172667189767521434929184995749807152300241229524621005815240753517450985897) (82141394114711075614204901211605874516960454777724643607169906218533229077758933189728672858589954715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (82141394114711075614204901211605874516960454777724643607169906218533229077758933189728672858589954715 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (82141394114711075614204901211605874516960454777724643607169906218533229077758933189728672858589954715 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (27536017618933873410413993172667189767521434929184995749807152300241229524621005815240753517450985897 : Int) * 82141394114711075614204901211605874516960454777724643607169906218533229077758933189728672858589954715 = (27536017618933873410413993172667189767521434929184995749807152300241229524621005815240753517450985897 : Int) * 82141394114711075614204901211605874516960454777724643607169906218533229077758933189728672858589954715 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G021082P00LogY ^ 2) * q11EdgeS005G021082P00LogH2)) = q11EdgeS005G021082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P00LogY ^ 2) 1 4 q11EdgeS005G021082P00LogH2 q11EdgeS005G021082P00LogH1 q11EdgeS005G021082P00LogH2_exact hBridge32
theorem q11EdgeS005G021082P00LogH0_exact : hsum (q11EdgeS005G021082P00LogY ^ 2) 0 6 = q11EdgeS005G021082P00LogH0 := by
  have hBridge1 : q11EdgeS005G021082P00LogY = N3.frac (-194406115123) (2004617140429) := by simp only [q11EdgeS005G021082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2004617140429 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2004617140429 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4018489879701741106304041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-194406115123 : Int) * (-194406115123 : Int) * (4018489879701741106304041 : Int) = (37793737597217129305129 : Int) * 2004617140429 * 2004617140429 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P00LogY * q11EdgeS005G021082P00LogY) = N3.frac (37793737597217129305129) (4018489879701741106304041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P00LogY ^ 2) = (q11EdgeS005G021082P00LogY * q11EdgeS005G021082P00LogY) := pow_two q11EdgeS005G021082P00LogY
  have hBridge8 : (q11EdgeS005G021082P00LogY ^ 2) = N3.frac (37793737597217129305129) (4018489879701741106304041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P00LogH0 = N3.frac (331125049978920949571239317789177827833476028078246909086945527876818941594608989348930011578125779385202473496444694800269028) (330084360954558615144299696831025690911021120156430581972288969171980361160840108352128833918316941770933221331792563211503315) := by simp only [q11EdgeS005G021082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P00LogH1 = N3.frac (27536017618933873410413993172667189767521434929184995749807152300241229524621005815240753517450985897) (82141394114711075614204901211605874516960454777724643607169906218533229077758933189728672858589954715) := by simp only [q11EdgeS005G021082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4018489879701741106304041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (82141394114711075614204901211605874516960454777724643607169906218533229077758933189728672858589954715 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (330084360954558615144299696831025690911021120156430581972288969171980361160840108352128833918316941770933221331792563211503315 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (37793737597217129305129 : Int) * (27536017618933873410413993172667189767521434929184995749807152300241229524621005815240753517450985897 : Int) * (330084360954558615144299696831025690911021120156430581972288969171980361160840108352128833918316941770933221331792563211503315 : Int) = (1040689024362334426939620958152136922454907921816327114656558704838580433768880996801177659808837614269252164652131588765713 : Int) * 4018489879701741106304041 * 82141394114711075614204901211605874516960454777724643607169906218533229077758933189728672858589954715 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P00LogY ^ 2) * q11EdgeS005G021082P00LogH1) = N3.frac (1040689024362334426939620958152136922454907921816327114656558704838580433768880996801177659808837614269252164652131588765713) (330084360954558615144299696831025690911021120156430581972288969171980361160840108352128833918316941770933221331792563211503315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (330084360954558615144299696831025690911021120156430581972288969171980361160840108352128833918316941770933221331792563211503315 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (330084360954558615144299696831025690911021120156430581972288969171980361160840108352128833918316941770933221331792563211503315 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 330084360954558615144299696831025690911021120156430581972288969171980361160840108352128833918316941770933221331792563211503315 + (1040689024362334426939620958152136922454907921816327114656558704838580433768880996801177659808837614269252164652131588765713 : Int) * 1) * (330084360954558615144299696831025690911021120156430581972288969171980361160840108352128833918316941770933221331792563211503315 : Int) = (331125049978920949571239317789177827833476028078246909086945527876818941594608989348930011578125779385202473496444694800269028 : Int) * 1 * 330084360954558615144299696831025690911021120156430581972288969171980361160840108352128833918316941770933221331792563211503315 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G021082P00LogY ^ 2) * q11EdgeS005G021082P00LogH1)) = N3.frac (331125049978920949571239317789177827833476028078246909086945527876818941594608989348930011578125779385202473496444694800269028) (330084360954558615144299696831025690911021120156430581972288969171980361160840108352128833918316941770933221331792563211503315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (330084360954558615144299696831025690911021120156430581972288969171980361160840108352128833918316941770933221331792563211503315 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (330084360954558615144299696831025690911021120156430581972288969171980361160840108352128833918316941770933221331792563211503315 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (331125049978920949571239317789177827833476028078246909086945527876818941594608989348930011578125779385202473496444694800269028 : Int) * 330084360954558615144299696831025690911021120156430581972288969171980361160840108352128833918316941770933221331792563211503315 = (331125049978920949571239317789177827833476028078246909086945527876818941594608989348930011578125779385202473496444694800269028 : Int) * 330084360954558615144299696831025690911021120156430581972288969171980361160840108352128833918316941770933221331792563211503315 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G021082P00LogY ^ 2) * q11EdgeS005G021082P00LogH1)) = q11EdgeS005G021082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P00LogY ^ 2) 0 5 q11EdgeS005G021082P00LogH1 q11EdgeS005G021082P00LogH0 q11EdgeS005G021082P00LogH1_exact hBridge32
theorem q11EdgeS005G021082P00LogP0_exact : (q11EdgeS005G021082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G021082P00LogP0 := by
  have hBridge1 : q11EdgeS005G021082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G021082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G021082P00LogP1_exact : (q11EdgeS005G021082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G021082P00LogP1 := by
  have hBridge1 : q11EdgeS005G021082P00LogP1 = N3.frac (37793737597217129305129) (4018489879701741106304041) := by simp only [q11EdgeS005G021082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P00LogY = N3.frac (-194406115123) (2004617140429) := by simp only [q11EdgeS005G021082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2004617140429 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2004617140429 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4018489879701741106304041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-194406115123 : Int) * (-194406115123 : Int) * (4018489879701741106304041 : Int) = (37793737597217129305129 : Int) * 2004617140429 * 2004617140429 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P00LogY * q11EdgeS005G021082P00LogY) = N3.frac (37793737597217129305129) (4018489879701741106304041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P00LogY ^ 2) = (q11EdgeS005G021082P00LogY * q11EdgeS005G021082P00LogY) := pow_two q11EdgeS005G021082P00LogY
  have hBridge10 : (q11EdgeS005G021082P00LogY ^ 2) = N3.frac (37793737597217129305129) (4018489879701741106304041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4018489879701741106304041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4018489879701741106304041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (37793737597217129305129 : Int) * (4018489879701741106304041 : Int) = (37793737597217129305129 : Int) * 1 * 4018489879701741106304041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P00LogP0 * (q11EdgeS005G021082P00LogY ^ 2)) = N3.frac (37793737597217129305129) (4018489879701741106304041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4018489879701741106304041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4018489879701741106304041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (37793737597217129305129 : Int) * 4018489879701741106304041 = (37793737597217129305129 : Int) * 4018489879701741106304041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P00LogP0 * (q11EdgeS005G021082P00LogY ^ 2)) = q11EdgeS005G021082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P00LogY ^ 2) 0 q11EdgeS005G021082P00LogP0 q11EdgeS005G021082P00LogP1 q11EdgeS005G021082P00LogP0_exact hBridge19
theorem q11EdgeS005G021082P00LogP2_exact : (q11EdgeS005G021082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G021082P00LogP2 := by
  have hBridge1 : q11EdgeS005G021082P00LogP2 = N3.frac (1428366601567303590374375889605171802385706641) (16148260913265313708214544290878897371311132929681) := by simp only [q11EdgeS005G021082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P00LogP1 = N3.frac (37793737597217129305129) (4018489879701741106304041) := by simp only [q11EdgeS005G021082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P00LogY = N3.frac (-194406115123) (2004617140429) := by simp only [q11EdgeS005G021082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2004617140429 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2004617140429 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4018489879701741106304041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-194406115123 : Int) * (-194406115123 : Int) * (4018489879701741106304041 : Int) = (37793737597217129305129 : Int) * 2004617140429 * 2004617140429 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P00LogY * q11EdgeS005G021082P00LogY) = N3.frac (37793737597217129305129) (4018489879701741106304041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P00LogY ^ 2) = (q11EdgeS005G021082P00LogY * q11EdgeS005G021082P00LogY) := pow_two q11EdgeS005G021082P00LogY
  have hBridge10 : (q11EdgeS005G021082P00LogY ^ 2) = N3.frac (37793737597217129305129) (4018489879701741106304041) := hBridge9.trans hBridge8
  have hInt11 : (4018489879701741106304041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4018489879701741106304041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16148260913265313708214544290878897371311132929681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (37793737597217129305129 : Int) * (37793737597217129305129 : Int) * (16148260913265313708214544290878897371311132929681 : Int) = (1428366601567303590374375889605171802385706641 : Int) * 4018489879701741106304041 * 4018489879701741106304041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P00LogP1 * (q11EdgeS005G021082P00LogY ^ 2)) = N3.frac (1428366601567303590374375889605171802385706641) (16148260913265313708214544290878897371311132929681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16148260913265313708214544290878897371311132929681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (16148260913265313708214544290878897371311132929681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1428366601567303590374375889605171802385706641 : Int) * 16148260913265313708214544290878897371311132929681 = (1428366601567303590374375889605171802385706641 : Int) * 16148260913265313708214544290878897371311132929681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P00LogP1 * (q11EdgeS005G021082P00LogY ^ 2)) = q11EdgeS005G021082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P00LogY ^ 2) 1 q11EdgeS005G021082P00LogP1 q11EdgeS005G021082P00LogP2 q11EdgeS005G021082P00LogP1_exact hBridge19
theorem q11EdgeS005G021082P00LogP3_exact : (q11EdgeS005G021082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G021082P00LogP3 := by
  have hBridge1 : q11EdgeS005G021082P00LogP3 = N3.frac (53983312532263461077112917195285478123345957540990954664401970661689) (64891623054739858456381210102863615942420094052094195126457173334259140921) := by simp only [q11EdgeS005G021082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P00LogP2 = N3.frac (1428366601567303590374375889605171802385706641) (16148260913265313708214544290878897371311132929681) := by simp only [q11EdgeS005G021082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P00LogY = N3.frac (-194406115123) (2004617140429) := by simp only [q11EdgeS005G021082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2004617140429 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2004617140429 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4018489879701741106304041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-194406115123 : Int) * (-194406115123 : Int) * (4018489879701741106304041 : Int) = (37793737597217129305129 : Int) * 2004617140429 * 2004617140429 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P00LogY * q11EdgeS005G021082P00LogY) = N3.frac (37793737597217129305129) (4018489879701741106304041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P00LogY ^ 2) = (q11EdgeS005G021082P00LogY * q11EdgeS005G021082P00LogY) := pow_two q11EdgeS005G021082P00LogY
  have hBridge10 : (q11EdgeS005G021082P00LogY ^ 2) = N3.frac (37793737597217129305129) (4018489879701741106304041) := hBridge9.trans hBridge8
  have hInt11 : (16148260913265313708214544290878897371311132929681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4018489879701741106304041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (64891623054739858456381210102863615942420094052094195126457173334259140921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1428366601567303590374375889605171802385706641 : Int) * (37793737597217129305129 : Int) * (64891623054739858456381210102863615942420094052094195126457173334259140921 : Int) = (53983312532263461077112917195285478123345957540990954664401970661689 : Int) * 16148260913265313708214544290878897371311132929681 * 4018489879701741106304041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P00LogP2 * (q11EdgeS005G021082P00LogY ^ 2)) = N3.frac (53983312532263461077112917195285478123345957540990954664401970661689) (64891623054739858456381210102863615942420094052094195126457173334259140921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64891623054739858456381210102863615942420094052094195126457173334259140921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (64891623054739858456381210102863615942420094052094195126457173334259140921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (53983312532263461077112917195285478123345957540990954664401970661689 : Int) * 64891623054739858456381210102863615942420094052094195126457173334259140921 = (53983312532263461077112917195285478123345957540990954664401970661689 : Int) * 64891623054739858456381210102863615942420094052094195126457173334259140921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P00LogP2 * (q11EdgeS005G021082P00LogY ^ 2)) = q11EdgeS005G021082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P00LogY ^ 2) 2 q11EdgeS005G021082P00LogP2 q11EdgeS005G021082P00LogP3 q11EdgeS005G021082P00LogP2_exact hBridge19
theorem q11EdgeS005G021082P00LogP4_exact : (q11EdgeS005G021082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G021082P00LogP4 := by
  have hBridge1 : q11EdgeS005G021082P00LogP4 = N3.frac (2040231148472928203558120577515038631294503570414622150650277779637922468103443776911502881) (260766330522892303537158416544780554022096681834046487641809226090581679611933121237233882090761761) := by simp only [q11EdgeS005G021082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P00LogP3 = N3.frac (53983312532263461077112917195285478123345957540990954664401970661689) (64891623054739858456381210102863615942420094052094195126457173334259140921) := by simp only [q11EdgeS005G021082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P00LogY = N3.frac (-194406115123) (2004617140429) := by simp only [q11EdgeS005G021082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2004617140429 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2004617140429 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4018489879701741106304041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-194406115123 : Int) * (-194406115123 : Int) * (4018489879701741106304041 : Int) = (37793737597217129305129 : Int) * 2004617140429 * 2004617140429 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P00LogY * q11EdgeS005G021082P00LogY) = N3.frac (37793737597217129305129) (4018489879701741106304041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P00LogY ^ 2) = (q11EdgeS005G021082P00LogY * q11EdgeS005G021082P00LogY) := pow_two q11EdgeS005G021082P00LogY
  have hBridge10 : (q11EdgeS005G021082P00LogY ^ 2) = N3.frac (37793737597217129305129) (4018489879701741106304041) := hBridge9.trans hBridge8
  have hInt11 : (64891623054739858456381210102863615942420094052094195126457173334259140921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4018489879701741106304041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (260766330522892303537158416544780554022096681834046487641809226090581679611933121237233882090761761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (53983312532263461077112917195285478123345957540990954664401970661689 : Int) * (37793737597217129305129 : Int) * (260766330522892303537158416544780554022096681834046487641809226090581679611933121237233882090761761 : Int) = (2040231148472928203558120577515038631294503570414622150650277779637922468103443776911502881 : Int) * 64891623054739858456381210102863615942420094052094195126457173334259140921 * 4018489879701741106304041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P00LogP3 * (q11EdgeS005G021082P00LogY ^ 2)) = N3.frac (2040231148472928203558120577515038631294503570414622150650277779637922468103443776911502881) (260766330522892303537158416544780554022096681834046487641809226090581679611933121237233882090761761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (260766330522892303537158416544780554022096681834046487641809226090581679611933121237233882090761761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (260766330522892303537158416544780554022096681834046487641809226090581679611933121237233882090761761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2040231148472928203558120577515038631294503570414622150650277779637922468103443776911502881 : Int) * 260766330522892303537158416544780554022096681834046487641809226090581679611933121237233882090761761 = (2040231148472928203558120577515038631294503570414622150650277779637922468103443776911502881 : Int) * 260766330522892303537158416544780554022096681834046487641809226090581679611933121237233882090761761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P00LogP3 * (q11EdgeS005G021082P00LogY ^ 2)) = q11EdgeS005G021082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P00LogY ^ 2) 3 q11EdgeS005G021082P00LogP3 q11EdgeS005G021082P00LogP4 q11EdgeS005G021082P00LogP3_exact hBridge19
theorem q11EdgeS005G021082P00LogP5_exact : (q11EdgeS005G021082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G021082P00LogP5 := by
  have hBridge1 : q11EdgeS005G021082P00LogP5 = N3.frac (77107960663054789755066679375395949338823536888190408847581537748787217799515767447352424389196230871278611576649) (1047886860173201952839046656606430764796892444941049466578695140228509083050286058260726456883545846891851496291404962576201) := by simp only [q11EdgeS005G021082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P00LogP4 = N3.frac (2040231148472928203558120577515038631294503570414622150650277779637922468103443776911502881) (260766330522892303537158416544780554022096681834046487641809226090581679611933121237233882090761761) := by simp only [q11EdgeS005G021082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P00LogY = N3.frac (-194406115123) (2004617140429) := by simp only [q11EdgeS005G021082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2004617140429 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2004617140429 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4018489879701741106304041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-194406115123 : Int) * (-194406115123 : Int) * (4018489879701741106304041 : Int) = (37793737597217129305129 : Int) * 2004617140429 * 2004617140429 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P00LogY * q11EdgeS005G021082P00LogY) = N3.frac (37793737597217129305129) (4018489879701741106304041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P00LogY ^ 2) = (q11EdgeS005G021082P00LogY * q11EdgeS005G021082P00LogY) := pow_two q11EdgeS005G021082P00LogY
  have hBridge10 : (q11EdgeS005G021082P00LogY ^ 2) = N3.frac (37793737597217129305129) (4018489879701741106304041) := hBridge9.trans hBridge8
  have hInt11 : (260766330522892303537158416544780554022096681834046487641809226090581679611933121237233882090761761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4018489879701741106304041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1047886860173201952839046656606430764796892444941049466578695140228509083050286058260726456883545846891851496291404962576201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2040231148472928203558120577515038631294503570414622150650277779637922468103443776911502881 : Int) * (37793737597217129305129 : Int) * (1047886860173201952839046656606430764796892444941049466578695140228509083050286058260726456883545846891851496291404962576201 : Int) = (77107960663054789755066679375395949338823536888190408847581537748787217799515767447352424389196230871278611576649 : Int) * 260766330522892303537158416544780554022096681834046487641809226090581679611933121237233882090761761 * 4018489879701741106304041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P00LogP4 * (q11EdgeS005G021082P00LogY ^ 2)) = N3.frac (77107960663054789755066679375395949338823536888190408847581537748787217799515767447352424389196230871278611576649) (1047886860173201952839046656606430764796892444941049466578695140228509083050286058260726456883545846891851496291404962576201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1047886860173201952839046656606430764796892444941049466578695140228509083050286058260726456883545846891851496291404962576201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1047886860173201952839046656606430764796892444941049466578695140228509083050286058260726456883545846891851496291404962576201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (77107960663054789755066679375395949338823536888190408847581537748787217799515767447352424389196230871278611576649 : Int) * 1047886860173201952839046656606430764796892444941049466578695140228509083050286058260726456883545846891851496291404962576201 = (77107960663054789755066679375395949338823536888190408847581537748787217799515767447352424389196230871278611576649 : Int) * 1047886860173201952839046656606430764796892444941049466578695140228509083050286058260726456883545846891851496291404962576201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P00LogP4 * (q11EdgeS005G021082P00LogY ^ 2)) = q11EdgeS005G021082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P00LogY ^ 2) 4 q11EdgeS005G021082P00LogP4 q11EdgeS005G021082P00LogP5 q11EdgeS005G021082P00LogP4_exact hBridge19
theorem q11EdgeS005G021082P00LogP6_exact : (q11EdgeS005G021082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G021082P00LogP6 := by
  have hBridge1 : q11EdgeS005G021082P00LogP6 = N3.frac (2914198031956033254355677334153819183488043556058898281704526688178732007466150120132598078765588141288934219670265341747850692492332721) (4210922742678445519046154964382283450386277296769445018920423311364714682105977078976503332434013511023959153894941571032968322285725955244936728241) := by simp only [q11EdgeS005G021082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P00LogP5 = N3.frac (77107960663054789755066679375395949338823536888190408847581537748787217799515767447352424389196230871278611576649) (1047886860173201952839046656606430764796892444941049466578695140228509083050286058260726456883545846891851496291404962576201) := by simp only [q11EdgeS005G021082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P00LogY = N3.frac (-194406115123) (2004617140429) := by simp only [q11EdgeS005G021082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2004617140429 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2004617140429 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4018489879701741106304041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-194406115123 : Int) * (-194406115123 : Int) * (4018489879701741106304041 : Int) = (37793737597217129305129 : Int) * 2004617140429 * 2004617140429 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P00LogY * q11EdgeS005G021082P00LogY) = N3.frac (37793737597217129305129) (4018489879701741106304041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P00LogY ^ 2) = (q11EdgeS005G021082P00LogY * q11EdgeS005G021082P00LogY) := pow_two q11EdgeS005G021082P00LogY
  have hBridge10 : (q11EdgeS005G021082P00LogY ^ 2) = N3.frac (37793737597217129305129) (4018489879701741106304041) := hBridge9.trans hBridge8
  have hInt11 : (1047886860173201952839046656606430764796892444941049466578695140228509083050286058260726456883545846891851496291404962576201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4018489879701741106304041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4210922742678445519046154964382283450386277296769445018920423311364714682105977078976503332434013511023959153894941571032968322285725955244936728241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (77107960663054789755066679375395949338823536888190408847581537748787217799515767447352424389196230871278611576649 : Int) * (37793737597217129305129 : Int) * (4210922742678445519046154964382283450386277296769445018920423311364714682105977078976503332434013511023959153894941571032968322285725955244936728241 : Int) = (2914198031956033254355677334153819183488043556058898281704526688178732007466150120132598078765588141288934219670265341747850692492332721 : Int) * 1047886860173201952839046656606430764796892444941049466578695140228509083050286058260726456883545846891851496291404962576201 * 4018489879701741106304041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P00LogP5 * (q11EdgeS005G021082P00LogY ^ 2)) = N3.frac (2914198031956033254355677334153819183488043556058898281704526688178732007466150120132598078765588141288934219670265341747850692492332721) (4210922742678445519046154964382283450386277296769445018920423311364714682105977078976503332434013511023959153894941571032968322285725955244936728241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4210922742678445519046154964382283450386277296769445018920423311364714682105977078976503332434013511023959153894941571032968322285725955244936728241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4210922742678445519046154964382283450386277296769445018920423311364714682105977078976503332434013511023959153894941571032968322285725955244936728241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2914198031956033254355677334153819183488043556058898281704526688178732007466150120132598078765588141288934219670265341747850692492332721 : Int) * 4210922742678445519046154964382283450386277296769445018920423311364714682105977078976503332434013511023959153894941571032968322285725955244936728241 = (2914198031956033254355677334153819183488043556058898281704526688178732007466150120132598078765588141288934219670265341747850692492332721 : Int) * 4210922742678445519046154964382283450386277296769445018920423311364714682105977078976503332434013511023959153894941571032968322285725955244936728241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P00LogP5 * (q11EdgeS005G021082P00LogY ^ 2)) = q11EdgeS005G021082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P00LogY ^ 2) 5 q11EdgeS005G021082P00LogP5 q11EdgeS005G021082P00LogP6 q11EdgeS005G021082P00LogP5_exact hBridge19
def q11EdgeS005G021082P00LogPositive : QI := ⟨((-26741477933 : Rat) / 137438953472), ((-213931823461 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G021082P00LogPositive_exact : logPos q11EdgeS005G021082P00LogArgument q11EdgeS005G021082P00LogK = q11EdgeS005G021082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G021082P00LogArgument q11EdgeS005G021082P00LogK q11EdgeS005G021082P00LogDown q11EdgeS005G021082P00LogUp q11EdgeS005G021082P00LogY q11EdgeS005G021082P00LogH0 q11EdgeS005G021082P00LogP6 q11EdgeS005G021082P00LogPositive
    q11EdgeS005G021082P00LogDown_exact q11EdgeS005G021082P00LogUp_exact q11EdgeS005G021082P00LogY_exact q11EdgeS005G021082P00LogH0_exact q11EdgeS005G021082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P00LogDown = N3.frac (905105512653) (1099511627776) := by simp only [q11EdgeS005G021082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G021082P00LogUp = N3.frac (452552756327) (549755813888) := by simp only [q11EdgeS005G021082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G021082P00LogY = N3.frac (-194406115123) (2004617140429) := by simp only [q11EdgeS005G021082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G021082P00LogH0 = N3.frac (331125049978920949571239317789177827833476028078246909086945527876818941594608989348930011578125779385202473496444694800269028) (330084360954558615144299696831025690911021120156430581972288969171980361160840108352128833918316941770933221331792563211503315) := by simp only [q11EdgeS005G021082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G021082P00LogP6 = N3.frac (2914198031956033254355677334153819183488043556058898281704526688178732007466150120132598078765588141288934219670265341747850692492332721) (4210922742678445519046154964382283450386277296769445018920423311364714682105977078976503332434013511023959153894941571032968322285725955244936728241) := by simp only [q11EdgeS005G021082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (905105512653 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G021082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2004617140429 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-194406115123 : Int) * 1 < (0 : Int) * 2004617140429 := by decide +kernel
  have hBridge16 : q11EdgeS005G021082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G021082P00LogY) = N3.frac (194406115123) (2004617140429) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-194406115123) (2004617140429))
  have hInt18 : (2004617140429 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (330084360954558615144299696831025690911021120156430581972288969171980361160840108352128833918316941770933221331792563211503315 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (661692767757061151902432391461182353721085173768408286388934192301195407501189952940135022443934771177352657296855351089652000033554022135 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-194406115123 : Int) * (331125049978920949571239317789177827833476028078246909086945527876818941594608989348930011578125779385202473496444694800269028 : Int) * (661692767757061151902432391461182353721085173768408286388934192301195407501189952940135022443934771177352657296855351089652000033554022135 : Int) = (-64372734586311234845662828303906886641313814387840449059975647108850868922668568379538768647726843175733772225214183668543700148739310444 : Int) * 2004617140429 * 330084360954558615144299696831025690911021120156430581972288969171980361160840108352128833918316941770933221331792563211503315 := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082P00LogY * q11EdgeS005G021082P00LogH0) = N3.frac (-64372734586311234845662828303906886641313814387840449059975647108850868922668568379538768647726843175733772225214183668543700148739310444) (661692767757061151902432391461182353721085173768408286388934192301195407501189952940135022443934771177352657296855351089652000033554022135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (661692767757061151902432391461182353721085173768408286388934192301195407501189952940135022443934771177352657296855351089652000033554022135 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (661692767757061151902432391461182353721085173768408286388934192301195407501189952940135022443934771177352657296855351089652000033554022135 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-64372734586311234845662828303906886641313814387840449059975647108850868922668568379538768647726843175733772225214183668543700148739310444 : Int) * (661692767757061151902432391461182353721085173768408286388934192301195407501189952940135022443934771177352657296855351089652000033554022135 : Int) = (-128745469172622469691325656607813773282627628775680898119951294217701737845337136759077537295453686351467544450428367337087400297478620888 : Int) * 1 * 661692767757061151902432391461182353721085173768408286388934192301195407501189952940135022443934771177352657296855351089652000033554022135 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G021082P00LogY * q11EdgeS005G021082P00LogH0)) = N3.frac (-128745469172622469691325656607813773282627628775680898119951294217701737845337136759077537295453686351467544450428367337087400297478620888) (661692767757061151902432391461182353721085173768408286388934192301195407501189952940135022443934771177352657296855351089652000033554022135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2004617140429 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4210922742678445519046154964382283450386277296769445018920423311364714682105977078976503332434013511023959153894941571032968322285725955244936728241 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8441287906995507252645171820367615396702670690112609073529596779134125443534755547586896404345261332804399266786976109612145737904153637487449498447508507155389 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (194406115123 : Int) * (2914198031956033254355677334153819183488043556058898281704526688178732007466150120132598078765588141288934219670265341747850692492332721 : Int) * (8441287906995507252645171820367615396702670690112609073529596779134125443534755547586896404345261332804399266786976109612145737904153637487449498447508507155389 : Int) = (566537918091664633720686149012149111975302456253224483521597100012300497843629275780098142125591549926220135515191775127789599762479706753545839683 : Int) * 2004617140429 * 4210922742678445519046154964382283450386277296769445018920423311364714682105977078976503332434013511023959153894941571032968322285725955244936728241 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G021082P00LogY) * q11EdgeS005G021082P00LogP6) = N3.frac (566537918091664633720686149012149111975302456253224483521597100012300497843629275780098142125591549926220135515191775127789599762479706753545839683) (8441287906995507252645171820367615396702670690112609073529596779134125443534755547586896404345261332804399266786976109612145737904153637487449498447508507155389) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2004617140429 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2004617140429 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4018489879701741106304041 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-194406115123 : Int) * (-194406115123 : Int) * (4018489879701741106304041 : Int) = (37793737597217129305129 : Int) * 2004617140429 * 2004617140429 := by decide +kernel
  have hBridge37 : (q11EdgeS005G021082P00LogY * q11EdgeS005G021082P00LogY) = N3.frac (37793737597217129305129) (4018489879701741106304041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G021082P00LogY ^ 2) = (q11EdgeS005G021082P00LogY * q11EdgeS005G021082P00LogY) := pow_two q11EdgeS005G021082P00LogY
  have hBridge39 : (q11EdgeS005G021082P00LogY ^ 2) = N3.frac (37793737597217129305129) (4018489879701741106304041) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4018489879701741106304041 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4018489879701741106304041 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4018489879701741106304041 - (37793737597217129305129 : Int) * 1) * (4018489879701741106304041 : Int) = (3980696142104523976998912 : Int) * 1 * 4018489879701741106304041 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G021082P00LogY ^ 2)) = N3.frac (3980696142104523976998912) (4018489879701741106304041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8441287906995507252645171820367615396702670690112609073529596779134125443534755547586896404345261332804399266786976109612145737904153637487449498447508507155389 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4018489879701741106304041 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (8361897929742851048487219240644717476863101173220765942306104829108955565025769115945693162895361954664653890738613066208817916998841582313977021053522933710848 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3980696142104523976998912 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (566537918091664633720686149012149111975302456253224483521597100012300497843629275780098142125591549926220135515191775127789599762479706753545839683 : Int) * 4018489879701741106304041 * (8361897929742851048487219240644717476863101173220765942306104829108955565025769115945693162895361954664653890738613066208817916998841582313977021053522933710848 : Int) = (566537918091664633720686149012149111975302456253224483521597100012300497843629275780098142125591549926220135515191775127789599762479706753545839683 : Int) * 8441287906995507252645171820367615396702670690112609073529596779134125443534755547586896404345261332804399266786976109612145737904153637487449498447508507155389 * (3980696142104523976998912 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G021082P00LogY) * q11EdgeS005G021082P00LogP6) / ((1 : Rat) - (q11EdgeS005G021082P00LogY ^ 2))) = N3.frac (566537918091664633720686149012149111975302456253224483521597100012300497843629275780098142125591549926220135515191775127789599762479706753545839683) (8361897929742851048487219240644717476863101173220765942306104829108955565025769115945693162895361954664653890738613066208817916998841582313977021053522933710848) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (8361897929742851048487219240644717476863101173220765942306104829108955565025769115945693162895361954664653890738613066208817916998841582313977021053522933710848 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (4180948964871425524243609620322358738431550586610382971153052414554477782512884557972846581447680977332326945369306533104408958499420791156988510526761466855424 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (566537918091664633720686149012149111975302456253224483521597100012300497843629275780098142125591549926220135515191775127789599762479706753545839683 : Int) * (4180948964871425524243609620322358738431550586610382971153052414554477782512884557972846581447680977332326945369306533104408958499420791156988510526761466855424 : Int) = (566537918091664633720686149012149111975302456253224483521597100012300497843629275780098142125591549926220135515191775127789599762479706753545839683 : Int) * 1 * 8361897929742851048487219240644717476863101173220765942306104829108955565025769115945693162895361954664653890738613066208817916998841582313977021053522933710848 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G021082P00LogY) * q11EdgeS005G021082P00LogP6) / ((1 : Rat) - (q11EdgeS005G021082P00LogY ^ 2)))) = N3.frac (566537918091664633720686149012149111975302456253224483521597100012300497843629275780098142125591549926220135515191775127789599762479706753545839683) (4180948964871425524243609620322358738431550586610382971153052414554477782512884557972846581447680977332326945369306533104408958499420791156988510526761466855424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G021082P00LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G021082P00LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G021082P00LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G021082P00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((452552756327 : Int) * 1099511627776 - (905105512653 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G021082P00LogUp - q11EdgeS005G021082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (905105512653 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (905105512653 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (905105512653 : Int) = (1 : Int) * 1099511627776 * (905105512653 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G021082P00LogUp - q11EdgeS005G021082P00LogDown) / q11EdgeS005G021082P00LogDown) = N3.frac (1) (905105512653) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (661692767757061151902432391461182353721085173768408286388934192301195407501189952940135022443934771177352657296855351089652000033554022135 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (4180948964871425524243609620322358738431550586610382971153052414554477782512884557972846581447680977332326945369306533104408958499420791156988510526761466855424 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (438999641311499680045579010133847667535312811594090211971070503528220167163852878587148891052006502619894329263777185975962940642439183071483793605309954019819520 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-128745469172622469691325656607813773282627628775680898119951294217701737845337136759077537295453686351467544450428367337087400297478620888 : Int) * 4180948964871425524243609620322358738431550586610382971153052414554477782512884557972846581447680977332326945369306533104408958499420791156988510526761466855424 - (566537918091664633720686149012149111975302456253224483521597100012300497843629275780098142125591549926220135515191775127789599762479706753545839683 : Int) * 661692767757061151902432391461182353721085173768408286388934192301195407501189952940135022443934771177352657296855351089652000033554022135) * (438999641311499680045579010133847667535312811594090211971070503528220167163852878587148891052006502619894329263777185975962940642439183071483793605309954019819520 : Int) = (-85416098741542017411613840970804105569709498995832143083501168506542002270235577455187501930615168912199466644112630785518309053106752426035545624570018119245691 : Int) * 661692767757061151902432391461182353721085173768408286388934192301195407501189952940135022443934771177352657296855351089652000033554022135 * 4180948964871425524243609620322358738431550586610382971153052414554477782512884557972846581447680977332326945369306533104408958499420791156988510526761466855424 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G021082P00LogY * q11EdgeS005G021082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082P00LogY) * q11EdgeS005G021082P00LogP6) / ((1 : Rat) - (q11EdgeS005G021082P00LogY ^ 2))))) = N3.frac (-85416098741542017411613840970804105569709498995832143083501168506542002270235577455187501930615168912199466644112630785518309053106752426035545624570018119245691) (438999641311499680045579010133847667535312811594090211971070503528220167163852878587148891052006502619894329263777185975962940642439183071483793605309954019819520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G021082P00LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (438999641311499680045579010133847667535312811594090211971070503528220167163852878587148891052006502619894329263777185975962940642439183071483793605309954019819520 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (438999641311499680045579010133847667535312811594090211971070503528220167163852878587148891052006502619894329263777185975962940642439183071483793605309954019819520 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-85416098741542017411613840970804105569709498995832143083501168506542002270235577455187501930615168912199466644112630785518309053106752426035545624570018119245691 : Int) * 1 + (0 : Int) * 438999641311499680045579010133847667535312811594090211971070503528220167163852878587148891052006502619894329263777185975962940642439183071483793605309954019819520) * (438999641311499680045579010133847667535312811594090211971070503528220167163852878587148891052006502619894329263777185975962940642439183071483793605309954019819520 : Int) = (-85416098741542017411613840970804105569709498995832143083501168506542002270235577455187501930615168912199466644112630785518309053106752426035545624570018119245691 : Int) * 438999641311499680045579010133847667535312811594090211971070503528220167163852878587148891052006502619894329263777185975962940642439183071483793605309954019819520 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G021082P00LogY * q11EdgeS005G021082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082P00LogY) * q11EdgeS005G021082P00LogP6) / ((1 : Rat) - (q11EdgeS005G021082P00LogY ^ 2))))) + ((q11EdgeS005G021082P00LogK : Rat) * L2.lo)) = N3.frac (-85416098741542017411613840970804105569709498995832143083501168506542002270235577455187501930615168912199466644112630785518309053106752426035545624570018119245691) (438999641311499680045579010133847667535312811594090211971070503528220167163852878587148891052006502619894329263777185975962940642439183071483793605309954019819520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (661692767757061151902432391461182353721085173768408286388934192301195407501189952940135022443934771177352657296855351089652000033554022135 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4180948964871425524243609620322358738431550586610382971153052414554477782512884557972846581447680977332326945369306533104408958499420791156988510526761466855424 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (438999641311499680045579010133847667535312811594090211971070503528220167163852878587148891052006502619894329263777185975962940642439183071483793605309954019819520 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-128745469172622469691325656607813773282627628775680898119951294217701737845337136759077537295453686351467544450428367337087400297478620888 : Int) * 4180948964871425524243609620322358738431550586610382971153052414554477782512884557972846581447680977332326945369306533104408958499420791156988510526761466855424 + (566537918091664633720686149012149111975302456253224483521597100012300497843629275780098142125591549926220135515191775127789599762479706753545839683 : Int) * 661692767757061151902432391461182353721085173768408286388934192301195407501189952940135022443934771177352657296855351089652000033554022135) * (438999641311499680045579010133847667535312811594090211971070503528220167163852878587148891052006502619894329263777185975962940642439183071483793605309954019819520 : Int) = (-85416098741423044448814591397722761478416947682317329567687991365002466879232994350640339782701348302353092418628124557060118780329916610085424886151773492912261 : Int) * 661692767757061151902432391461182353721085173768408286388934192301195407501189952940135022443934771177352657296855351089652000033554022135 * 4180948964871425524243609620322358738431550586610382971153052414554477782512884557972846581447680977332326945369306533104408958499420791156988510526761466855424 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G021082P00LogY * q11EdgeS005G021082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082P00LogY) * q11EdgeS005G021082P00LogP6) / ((1 : Rat) - (q11EdgeS005G021082P00LogY ^ 2))))) = N3.frac (-85416098741423044448814591397722761478416947682317329567687991365002466879232994350640339782701348302353092418628124557060118780329916610085424886151773492912261) (438999641311499680045579010133847667535312811594090211971070503528220167163852878587148891052006502619894329263777185975962940642439183071483793605309954019819520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (438999641311499680045579010133847667535312811594090211971070503528220167163852878587148891052006502619894329263777185975962940642439183071483793605309954019819520 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (905105512653 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (438999641311499680045579010133847667535312811594090211971070503528220167163852878587148891052006502619894329263777185975962940642439183071483793605309954019819520 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-85416098741423044448814591397722761478416947682317329567687991365002466879232994350640339782701348302353092418628124557060118780329916610085424886151773492912261 : Int) * 905105512653 + (1 : Int) * 438999641311499680045579010133847667535312811594090211971070503528220167163852878587148891052006502619894329263777185975962940642439183071483793605309954019819520) * (438999641311499680045579010133847667535312811594090211971070503528220167163852878587148891052006502619894329263777185975962940642439183071483793605309954019819520 : Int) = (-85416098740938018520705142707291950119837432313745704654285829757661091000025773570792147112158558505280721075991073151586209106248183779507913559821049636364421 : Int) * 438999641311499680045579010133847667535312811594090211971070503528220167163852878587148891052006502619894329263777185975962940642439183071483793605309954019819520 * 905105512653 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G021082P00LogY * q11EdgeS005G021082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082P00LogY) * q11EdgeS005G021082P00LogP6) / ((1 : Rat) - (q11EdgeS005G021082P00LogY ^ 2))))) + ((q11EdgeS005G021082P00LogUp - q11EdgeS005G021082P00LogDown) / q11EdgeS005G021082P00LogDown)) = N3.frac (-85416098740938018520705142707291950119837432313745704654285829757661091000025773570792147112158558505280721075991073151586209106248183779507913559821049636364421) (438999641311499680045579010133847667535312811594090211971070503528220167163852878587148891052006502619894329263777185975962940642439183071483793605309954019819520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G021082P00LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (438999641311499680045579010133847667535312811594090211971070503528220167163852878587148891052006502619894329263777185975962940642439183071483793605309954019819520 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (438999641311499680045579010133847667535312811594090211971070503528220167163852878587148891052006502619894329263777185975962940642439183071483793605309954019819520 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-85416098740938018520705142707291950119837432313745704654285829757661091000025773570792147112158558505280721075991073151586209106248183779507913559821049636364421 : Int) * 1 + (0 : Int) * 438999641311499680045579010133847667535312811594090211971070503528220167163852878587148891052006502619894329263777185975962940642439183071483793605309954019819520) * (438999641311499680045579010133847667535312811594090211971070503528220167163852878587148891052006502619894329263777185975962940642439183071483793605309954019819520 : Int) = (-85416098740938018520705142707291950119837432313745704654285829757661091000025773570792147112158558505280721075991073151586209106248183779507913559821049636364421 : Int) * 438999641311499680045579010133847667535312811594090211971070503528220167163852878587148891052006502619894329263777185975962940642439183071483793605309954019819520 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G021082P00LogY * q11EdgeS005G021082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082P00LogY) * q11EdgeS005G021082P00LogP6) / ((1 : Rat) - (q11EdgeS005G021082P00LogY ^ 2))))) + ((q11EdgeS005G021082P00LogUp - q11EdgeS005G021082P00LogDown) / q11EdgeS005G021082P00LogDown)) + ((q11EdgeS005G021082P00LogK : Rat) * L2.hi)) = N3.frac (-85416098740938018520705142707291950119837432313745704654285829757661091000025773570792147112158558505280721075991073151586209106248183779507913559821049636364421) (438999641311499680045579010133847667535312811594090211971070503528220167163852878587148891052006502619894329263777185975962940642439183071483793605309954019819520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (438999641311499680045579010133847667535312811594090211971070503528220167163852878587148891052006502619894329263777185975962940642439183071483793605309954019819520 : Nat) := by decide +kernel
  have hInt114 : (-213931823464 : Int) * 438999641311499680045579010133847667535312811594090211971070503528220167163852878587148891052006502619894329263777185975962940642439183071483793605309954019819520 ≤ (-85416098741542017411613840970804105569709498995832143083501168506542002270235577455187501930615168912199466644112630785518309053106752426035545624570018119245691 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-85416098741542017411613840970804105569709498995832143083501168506542002270235577455187501930615168912199466644112630785518309053106752426035545624570018119245691 : Int) * 1099511627776 < ((-213931823464 : Int)+1) * 438999641311499680045579010133847667535312811594090211971070503528220167163852878587148891052006502619894329263777185975962940642439183071483793605309954019819520 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G021082P00LogY * q11EdgeS005G021082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082P00LogY) * q11EdgeS005G021082P00LogP6) / ((1 : Rat) - (q11EdgeS005G021082P00LogY ^ 2))))) + ((q11EdgeS005G021082P00LogK : Rat) * L2.lo))) = N3.frac (-213931823464) 1099511627776 := root129_rdn_cert (-213931823464 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (438999641311499680045579010133847667535312811594090211971070503528220167163852878587148891052006502619894329263777185975962940642439183071483793605309954019819520 : Nat) := by decide +kernel
  have hInt118 : ((-213931823461 : Int)-1) * 438999641311499680045579010133847667535312811594090211971070503528220167163852878587148891052006502619894329263777185975962940642439183071483793605309954019819520 < (-85416098740938018520705142707291950119837432313745704654285829757661091000025773570792147112158558505280721075991073151586209106248183779507913559821049636364421 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-85416098740938018520705142707291950119837432313745704654285829757661091000025773570792147112158558505280721075991073151586209106248183779507913559821049636364421 : Int) * 1099511627776 ≤ (-213931823461 : Int) * 438999641311499680045579010133847667535312811594090211971070503528220167163852878587148891052006502619894329263777185975962940642439183071483793605309954019819520 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G021082P00LogY * q11EdgeS005G021082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082P00LogY) * q11EdgeS005G021082P00LogP6) / ((1 : Rat) - (q11EdgeS005G021082P00LogY ^ 2))))) + ((q11EdgeS005G021082P00LogUp - q11EdgeS005G021082P00LogDown) / q11EdgeS005G021082P00LogDown)) + ((q11EdgeS005G021082P00LogK : Rat) * L2.hi))) = N3.frac (-213931823461) 1099511627776 := root129_rup_cert (-213931823461 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G021082P00LogPositive.lo = N3.frac (-26741477933) (137438953472) := by simp only [q11EdgeS005G021082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G021082P00LogPositive.hi = N3.frac (-213931823461) (1099511627776) := by simp only [q11EdgeS005G021082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-213931823464 : Int) * 137438953472 = (-26741477933 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G021082P00LogY * q11EdgeS005G021082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082P00LogY) * q11EdgeS005G021082P00LogP6) / ((1 : Rat) - (q11EdgeS005G021082P00LogY ^ 2))))) + ((q11EdgeS005G021082P00LogK : Rat) * L2.lo))) = q11EdgeS005G021082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-213931823461 : Int) * 1099511627776 = (-213931823461 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G021082P00LogY * q11EdgeS005G021082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082P00LogY) * q11EdgeS005G021082P00LogP6) / ((1 : Rat) - (q11EdgeS005G021082P00LogY ^ 2))))) + ((q11EdgeS005G021082P00LogUp - q11EdgeS005G021082P00LogDown) / q11EdgeS005G021082P00LogDown)) + ((q11EdgeS005G021082P00LogK : Rat) * L2.hi))) = q11EdgeS005G021082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G021082P00LogValue : QI := ⟨((-26741477933 : Rat) / 137438953472), ((-213931823461 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G021082P00LogValue_exact : logI q11EdgeS005G021082P00LogArgument = q11EdgeS005G021082P00LogValue := by
  refine q11LogI082_exact q11EdgeS005G021082P00LogArgument q11EdgeS005G021082P00LogK q11EdgeS005G021082P00LogPositive q11EdgeS005G021082P00LogValue q11EdgeS005G021082P00LogK_exact q11EdgeS005G021082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P00LogArgument = N3.frac (556033000156110667541625268153854345411223921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (675462408030653980970098047889188498025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 675462408030653980970098047889188498025000000 < (556033000156110667541625268153854345411223921 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G021082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082P00LogPositive.lo = N3.frac (-26741477933) (137438953472) := by simp only [q11EdgeS005G021082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G021082P00LogPositive.hi = N3.frac (-213931823461) (1099511627776) := by simp only [q11EdgeS005G021082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G021082P00LogValue.lo = N3.frac (-26741477933) (137438953472) := by simp only [q11EdgeS005G021082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G021082P00LogValue.hi = N3.frac (-213931823461) (1099511627776) := by simp only [q11EdgeS005G021082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-26741477933 : Int) * 137438953472 = (-26741477933 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G021082P00LogPositive.lo = q11EdgeS005G021082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-213931823461 : Int) * 1099511627776 = (-213931823461 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G021082P00LogPositive.hi = q11EdgeS005G021082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G021082P00AtanMagnitude : Rat := ((2381938213399275127911 : Rat) / 23459739352850000000000)
def q11EdgeS005G021082P00AtanReduced : Rat := ((2381938213399275127911 : Rat) / 23459739352850000000000)
def q11EdgeS005G021082P00AtanRatio : Rat := ((2381938213399275127911 : Rat) / 23459739352850000000000)
def q11EdgeS005G021082P00AtanDown : Rat := ((27909184357 : Rat) / 274877906944)
def q11EdgeS005G021082P00AtanUp : Rat := ((111636737429 : Rat) / 1099511627776)
def q11EdgeS005G021082P00AtanIndex : Nat := 0
theorem q11EdgeS005G021082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G021082P00AtanArgument = q11EdgeS005G021082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G021082P00AtanArgument = N3.frac (2381938213399275127911) (23459739352850000000000) := by simp only [q11EdgeS005G021082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 23459739352850000000000 ≤ (2381938213399275127911 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G021082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G021082P00AtanMagnitude = N3.frac (2381938213399275127911) (23459739352850000000000) := by simp only [q11EdgeS005G021082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2381938213399275127911 : Int) * 23459739352850000000000 = (2381938213399275127911 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G021082P00AtanArgument = q11EdgeS005G021082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G021082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G021082P00AtanMagnitude = q11EdgeS005G021082P00AtanReduced := by
  have hBridge1 : q11EdgeS005G021082P00AtanMagnitude = N3.frac (2381938213399275127911) (23459739352850000000000) := by simp only [q11EdgeS005G021082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (2381938213399275127911 : Int) * 1 ≤ (1 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G021082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G021082P00AtanReduced = N3.frac (2381938213399275127911) (23459739352850000000000) := by simp only [q11EdgeS005G021082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2381938213399275127911 : Int) * 23459739352850000000000 = (2381938213399275127911 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G021082P00AtanMagnitude = q11EdgeS005G021082P00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G021082P00AtanIndex_exact : atIdx q11EdgeS005G021082P00AtanReduced = q11EdgeS005G021082P00AtanIndex := by
  have hBridge1 : q11EdgeS005G021082P00AtanReduced = N3.frac (2381938213399275127911) (23459739352850000000000) := by simp only [q11EdgeS005G021082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (2381938213399275127911 : Int) * 8 < (1 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge13 : q11EdgeS005G021082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G021082P00AtanIndex]
theorem q11EdgeS005G021082P00AtanRatio_exact : (q11EdgeS005G021082P00AtanReduced - (q11EdgeS005G021082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G021082P00AtanReduced * ((q11EdgeS005G021082P00AtanIndex : Rat) / 4)) = q11EdgeS005G021082P00AtanRatio := by
  have hBridge1 : q11EdgeS005G021082P00AtanReduced = N3.frac (2381938213399275127911) (23459739352850000000000) := by simp only [q11EdgeS005G021082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G021082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G021082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G021082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G021082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((2381938213399275127911 : Int) * 1 - (0 : Int) * 23459739352850000000000) * (23459739352850000000000 : Int) = (2381938213399275127911 : Int) * 23459739352850000000000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G021082P00AtanReduced - ((q11EdgeS005G021082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (2381938213399275127911) (23459739352850000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2381938213399275127911 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 23459739352850000000000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082P00AtanReduced * ((q11EdgeS005G021082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G021082P00AtanReduced * ((q11EdgeS005G021082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (2381938213399275127911 : Int) * 1 * (23459739352850000000000 : Int) = (2381938213399275127911 : Int) * 23459739352850000000000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G021082P00AtanReduced - ((q11EdgeS005G021082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G021082P00AtanReduced * ((q11EdgeS005G021082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2381938213399275127911) (23459739352850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G021082P00AtanRatio = N3.frac (2381938213399275127911) (23459739352850000000000) := by simp only [q11EdgeS005G021082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (2381938213399275127911 : Int) * 23459739352850000000000 = (2381938213399275127911 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G021082P00AtanReduced - ((q11EdgeS005G021082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G021082P00AtanReduced * ((q11EdgeS005G021082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G021082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G021082P00AtanDown_exact : rdn q11EdgeS005G021082P00AtanRatio = q11EdgeS005G021082P00AtanDown := by
  have hBridge1 : q11EdgeS005G021082P00AtanRatio = N3.frac (2381938213399275127911) (23459739352850000000000) := by simp only [q11EdgeS005G021082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (23459739352850000000000 : Nat) := by decide +kernel
  have hInt3 : (111636737428 : Int) * 23459739352850000000000 ≤ (2381938213399275127911 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (2381938213399275127911 : Int) * 1099511627776 < ((111636737428 : Int)+1) * 23459739352850000000000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G021082P00AtanRatio) = N3.frac (111636737428) 1099511627776 := root129_rdn_cert (111636737428 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G021082P00AtanDown = N3.frac (27909184357) (274877906944) := by simp only [q11EdgeS005G021082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (111636737428 : Int) * 274877906944 = (27909184357 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G021082P00AtanRatio) = q11EdgeS005G021082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G021082P00AtanUp_exact : rup q11EdgeS005G021082P00AtanRatio = q11EdgeS005G021082P00AtanUp := by
  have hBridge1 : q11EdgeS005G021082P00AtanRatio = N3.frac (2381938213399275127911) (23459739352850000000000) := by simp only [q11EdgeS005G021082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (23459739352850000000000 : Nat) := by decide +kernel
  have hInt3 : ((111636737429 : Int)-1) * 23459739352850000000000 < (2381938213399275127911 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (2381938213399275127911 : Int) * 1099511627776 ≤ (111636737429 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G021082P00AtanRatio) = N3.frac (111636737429) 1099511627776 := root129_rup_cert (111636737429 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G021082P00AtanUp = N3.frac (111636737429) (1099511627776) := by simp only [q11EdgeS005G021082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (111636737429 : Int) * 1099511627776 = (111636737429 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G021082P00AtanRatio) = q11EdgeS005G021082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G021082P00AtanH0 : Rat := ((8503854917880497570748539701724348169353867741160951350870138732000383618884534554962173368541963803962848699268468573 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G021082P00AtanH1 : Rat := ((37413280977429586579516546222048560150862235153353368841302963834962581457569705963961051685083 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G021082P00AtanH2 : Rat := ((296748192563738652423255546585523281333005517418564659646907837382289453 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G021082P00AtanH3 : Rat := ((560696572830871624229624956071353566065803881039 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G021082P00AtanH4 : Rat := ((824126197841800436079455 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G021082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G021082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G021082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G021082P00AtanP1 : Rat := ((778922571473013503449 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G021082P00AtanP2 : Rat := ((606720372350131829672166669203097134895601 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G021082P00AtanP3 : Rat := ((472588192596028925896395795566423030798017376208593381868427849 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G021082P00AtanP4 : Rat := ((368109610224682612018067497319387206485631215566042814702146020048939949417169151201 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G021082P00AtanP5 : Rat := ((286728884180138484197731587828291190013894499636114885676962632573333065586752226707802683612430615992249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G021082P00AtanP6 : Rat := ((223339599781181329293409817191486222679465890606734771464420366956069142388715067731561499676653677567916212109101866918766801 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G021082P00AtanH6_exact : hsum (-q11EdgeS005G021082P00AtanDown ^ 2) 6 0 = q11EdgeS005G021082P00AtanH6 := by
  have hBridge1 : q11EdgeS005G021082P00AtanDown = N3.frac (27909184357) (274877906944) := by simp only [q11EdgeS005G021082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27909184357 : Int) * (27909184357 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (778922571473013503449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G021082P00AtanDown * q11EdgeS005G021082P00AtanDown) = N3.frac (778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P00AtanDown ^ 2) = (q11EdgeS005G021082P00AtanDown * q11EdgeS005G021082P00AtanDown) := pow_two q11EdgeS005G021082P00AtanDown
  have hBridge8 : (q11EdgeS005G021082P00AtanDown ^ 2) = N3.frac (778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P00AtanDown ^ 2)) = N3.frac (-778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G021082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G021082P00AtanH5_exact : hsum (-q11EdgeS005G021082P00AtanDown ^ 2) 5 1 = q11EdgeS005G021082P00AtanH5 := by
  have hBridge1 : q11EdgeS005G021082P00AtanDown = N3.frac (27909184357) (274877906944) := by simp only [q11EdgeS005G021082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27909184357 : Int) * (27909184357 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (778922571473013503449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G021082P00AtanDown * q11EdgeS005G021082P00AtanDown) = N3.frac (778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P00AtanDown ^ 2) = (q11EdgeS005G021082P00AtanDown * q11EdgeS005G021082P00AtanDown) := pow_two q11EdgeS005G021082P00AtanDown
  have hBridge8 : (q11EdgeS005G021082P00AtanDown ^ 2) = N3.frac (778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P00AtanDown ^ 2)) = N3.frac (-778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-778922571473013503449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P00AtanDown ^ 2)) * q11EdgeS005G021082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G021082P00AtanDown ^ 2)) * q11EdgeS005G021082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G021082P00AtanDown ^ 2)) * q11EdgeS005G021082P00AtanH6)) = q11EdgeS005G021082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P00AtanDown ^ 2) 5 0 q11EdgeS005G021082P00AtanH6 q11EdgeS005G021082P00AtanH5 q11EdgeS005G021082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d51ae940c5d009f0 : q11EdgeS005G021082P00AtanH4 = N3.frac (824126197841800436079455) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G021082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P00AtanH4_exact : hsum (-q11EdgeS005G021082P00AtanDown ^ 2) 4 2 = q11EdgeS005G021082P00AtanH4 := by
  have hBridge1 : q11EdgeS005G021082P00AtanDown = N3.frac (27909184357) (274877906944) := by simp only [q11EdgeS005G021082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27909184357 : Int) * (27909184357 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (778922571473013503449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G021082P00AtanDown * q11EdgeS005G021082P00AtanDown) = N3.frac (778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P00AtanDown ^ 2) = (q11EdgeS005G021082P00AtanDown * q11EdgeS005G021082P00AtanDown) := pow_two q11EdgeS005G021082P00AtanDown
  have hBridge8 : (q11EdgeS005G021082P00AtanDown ^ 2) = N3.frac (778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P00AtanDown ^ 2)) = N3.frac (-778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P00AtanH4 = N3.frac (824126197841800436079455) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d51ae940c5d009f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-778922571473013503449 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-778922571473013503449 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P00AtanDown ^ 2)) * q11EdgeS005G021082P00AtanH5) = N3.frac (-778922571473013503449) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-778922571473013503449 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (824126197841800436079455 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G021082P00AtanDown ^ 2)) * q11EdgeS005G021082P00AtanH5)) = N3.frac (824126197841800436079455) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (824126197841800436079455 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (824126197841800436079455 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G021082P00AtanDown ^ 2)) * q11EdgeS005G021082P00AtanH5)) = q11EdgeS005G021082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P00AtanDown ^ 2) 4 1 q11EdgeS005G021082P00AtanH5 q11EdgeS005G021082P00AtanH4 q11EdgeS005G021082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_144989b552900988 : q11EdgeS005G021082P00AtanH3 = N3.frac (560696572830871624229624956071353566065803881039) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G021082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P00AtanH3_exact : hsum (-q11EdgeS005G021082P00AtanDown ^ 2) 3 3 = q11EdgeS005G021082P00AtanH3 := by
  have hBridge1 : q11EdgeS005G021082P00AtanDown = N3.frac (27909184357) (274877906944) := by simp only [q11EdgeS005G021082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27909184357 : Int) * (27909184357 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (778922571473013503449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G021082P00AtanDown * q11EdgeS005G021082P00AtanDown) = N3.frac (778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P00AtanDown ^ 2) = (q11EdgeS005G021082P00AtanDown * q11EdgeS005G021082P00AtanDown) := pow_two q11EdgeS005G021082P00AtanDown
  have hBridge8 : (q11EdgeS005G021082P00AtanDown ^ 2) = N3.frac (778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P00AtanDown ^ 2)) = N3.frac (-778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P00AtanH3 = N3.frac (560696572830871624229624956071353566065803881039) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_144989b552900988
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P00AtanH4 = N3.frac (824126197841800436079455) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d51ae940c5d009f0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-778922571473013503449 : Int) * (824126197841800436079455 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-641930497241212667065183975806643991680540295 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P00AtanDown ^ 2)) * q11EdgeS005G021082P00AtanH4) = N3.frac (-641930497241212667065183975806643991680540295) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-641930497241212667065183975806643991680540295 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (560696572830871624229624956071353566065803881039 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G021082P00AtanDown ^ 2)) * q11EdgeS005G021082P00AtanH4)) = N3.frac (560696572830871624229624956071353566065803881039) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (560696572830871624229624956071353566065803881039 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (560696572830871624229624956071353566065803881039 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G021082P00AtanDown ^ 2)) * q11EdgeS005G021082P00AtanH4)) = q11EdgeS005G021082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P00AtanDown ^ 2) 3 2 q11EdgeS005G021082P00AtanH4 q11EdgeS005G021082P00AtanH3 q11EdgeS005G021082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a70a2466d9e7f14a : q11EdgeS005G021082P00AtanH2 = N3.frac (296748192563738652423255546585523281333005517418564659646907837382289453) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G021082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P00AtanH2_exact : hsum (-q11EdgeS005G021082P00AtanDown ^ 2) 2 4 = q11EdgeS005G021082P00AtanH2 := by
  have hBridge1 : q11EdgeS005G021082P00AtanDown = N3.frac (27909184357) (274877906944) := by simp only [q11EdgeS005G021082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27909184357 : Int) * (27909184357 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (778922571473013503449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G021082P00AtanDown * q11EdgeS005G021082P00AtanDown) = N3.frac (778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P00AtanDown ^ 2) = (q11EdgeS005G021082P00AtanDown * q11EdgeS005G021082P00AtanDown) := pow_two q11EdgeS005G021082P00AtanDown
  have hBridge8 : (q11EdgeS005G021082P00AtanDown ^ 2) = N3.frac (778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P00AtanDown ^ 2)) = N3.frac (-778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P00AtanH2 = N3.frac (296748192563738652423255546585523281333005517418564659646907837382289453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a70a2466d9e7f14a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P00AtanH3 = N3.frac (560696572830871624229624956071353566065803881039) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_144989b552900988
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-778922571473013503449 : Int) * (560696572830871624229624956071353566065803881039 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-436739216325528324002463339870076715256627987713041604713798612203511 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P00AtanDown ^ 2)) * q11EdgeS005G021082P00AtanH3) = N3.frac (-436739216325528324002463339870076715256627987713041604713798612203511) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-436739216325528324002463339870076715256627987713041604713798612203511 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (296748192563738652423255546585523281333005517418564659646907837382289453 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G021082P00AtanDown ^ 2)) * q11EdgeS005G021082P00AtanH3)) = N3.frac (296748192563738652423255546585523281333005517418564659646907837382289453) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (296748192563738652423255546585523281333005517418564659646907837382289453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (296748192563738652423255546585523281333005517418564659646907837382289453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G021082P00AtanDown ^ 2)) * q11EdgeS005G021082P00AtanH3)) = q11EdgeS005G021082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P00AtanDown ^ 2) 2 3 q11EdgeS005G021082P00AtanH3 q11EdgeS005G021082P00AtanH2 q11EdgeS005G021082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_970fdf242571ebe8 : q11EdgeS005G021082P00AtanH1 = N3.frac (37413280977429586579516546222048560150862235153353368841302963834962581457569705963961051685083) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G021082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P00AtanH1_exact : hsum (-q11EdgeS005G021082P00AtanDown ^ 2) 1 5 = q11EdgeS005G021082P00AtanH1 := by
  have hBridge1 : q11EdgeS005G021082P00AtanDown = N3.frac (27909184357) (274877906944) := by simp only [q11EdgeS005G021082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27909184357 : Int) * (27909184357 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (778922571473013503449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G021082P00AtanDown * q11EdgeS005G021082P00AtanDown) = N3.frac (778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P00AtanDown ^ 2) = (q11EdgeS005G021082P00AtanDown * q11EdgeS005G021082P00AtanDown) := pow_two q11EdgeS005G021082P00AtanDown
  have hBridge8 : (q11EdgeS005G021082P00AtanDown ^ 2) = N3.frac (778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P00AtanDown ^ 2)) = N3.frac (-778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P00AtanH1 = N3.frac (37413280977429586579516546222048560150862235153353368841302963834962581457569705963961051685083) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_970fdf242571ebe8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P00AtanH2 = N3.frac (296748192563738652423255546585523281333005517418564659646907837382289453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a70a2466d9e7f14a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-778922571473013503449 : Int) * (296748192563738652423255546585523281333005517418564659646907837382289453 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-231143865231716294724330099756748265368900761593133070452911669106384962056756366308131823397 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P00AtanDown ^ 2)) * q11EdgeS005G021082P00AtanH2) = N3.frac (-231143865231716294724330099756748265368900761593133070452911669106384962056756366308131823397) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-231143865231716294724330099756748265368900761593133070452911669106384962056756366308131823397 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37413280977429586579516546222048560150862235153353368841302963834962581457569705963961051685083 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G021082P00AtanDown ^ 2)) * q11EdgeS005G021082P00AtanH2)) = N3.frac (37413280977429586579516546222048560150862235153353368841302963834962581457569705963961051685083) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37413280977429586579516546222048560150862235153353368841302963834962581457569705963961051685083 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37413280977429586579516546222048560150862235153353368841302963834962581457569705963961051685083 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G021082P00AtanDown ^ 2)) * q11EdgeS005G021082P00AtanH2)) = q11EdgeS005G021082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P00AtanDown ^ 2) 1 4 q11EdgeS005G021082P00AtanH2 q11EdgeS005G021082P00AtanH1 q11EdgeS005G021082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_20a67fd047fa2fa1 : q11EdgeS005G021082P00AtanH0 = N3.frac (8503854917880497570748539701724348169353867741160951350870138732000383618884534554962173368541963803962848699268468573) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G021082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P00AtanH0_exact : hsum (-q11EdgeS005G021082P00AtanDown ^ 2) 0 6 = q11EdgeS005G021082P00AtanH0 := by
  have hBridge1 : q11EdgeS005G021082P00AtanDown = N3.frac (27909184357) (274877906944) := by simp only [q11EdgeS005G021082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27909184357 : Int) * (27909184357 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (778922571473013503449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G021082P00AtanDown * q11EdgeS005G021082P00AtanDown) = N3.frac (778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P00AtanDown ^ 2) = (q11EdgeS005G021082P00AtanDown * q11EdgeS005G021082P00AtanDown) := pow_two q11EdgeS005G021082P00AtanDown
  have hBridge8 : (q11EdgeS005G021082P00AtanDown ^ 2) = N3.frac (778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P00AtanDown ^ 2)) = N3.frac (-778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P00AtanH0 = N3.frac (8503854917880497570748539701724348169353867741160951350870138732000383618884534554962173368541963803962848699268468573) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_20a67fd047fa2fa1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P00AtanH1 = N3.frac (37413280977429586579516546222048560150862235153353368841302963834962581457569705963961051685083) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_970fdf242571ebe8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-778922571473013503449 : Int) * (37413280977429586579516546222048560150862235153353368841302963834962581457569705963961051685083 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-29142049026181833660639919963003195308713294599221943157413558356580502255330118072228667281550739499336674882351267 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P00AtanDown ^ 2)) * q11EdgeS005G021082P00AtanH1) = N3.frac (-29142049026181833660639919963003195308713294599221943157413558356580502255330118072228667281550739499336674882351267) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-29142049026181833660639919963003195308713294599221943157413558356580502255330118072228667281550739499336674882351267 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8503854917880497570748539701724348169353867741160951350870138732000383618884534554962173368541963803962848699268468573 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G021082P00AtanDown ^ 2)) * q11EdgeS005G021082P00AtanH1)) = N3.frac (8503854917880497570748539701724348169353867741160951350870138732000383618884534554962173368541963803962848699268468573) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8503854917880497570748539701724348169353867741160951350870138732000383618884534554962173368541963803962848699268468573 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8503854917880497570748539701724348169353867741160951350870138732000383618884534554962173368541963803962848699268468573 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G021082P00AtanDown ^ 2)) * q11EdgeS005G021082P00AtanH1)) = q11EdgeS005G021082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P00AtanDown ^ 2) 0 5 q11EdgeS005G021082P00AtanH1 q11EdgeS005G021082P00AtanH0 q11EdgeS005G021082P00AtanH1_exact hBridge33
theorem q11EdgeS005G021082P00AtanP0_exact : (q11EdgeS005G021082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G021082P00AtanP0 := by
  have hBridge1 : q11EdgeS005G021082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G021082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d52ed379c5c03852 : q11EdgeS005G021082P00AtanP1 = N3.frac (778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G021082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P00AtanP1_exact : (q11EdgeS005G021082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G021082P00AtanP1 := by
  have hBridge1 : q11EdgeS005G021082P00AtanP1 = N3.frac (778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d52ed379c5c03852
  have hBridge2 : q11EdgeS005G021082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P00AtanDown = N3.frac (27909184357) (274877906944) := by simp only [q11EdgeS005G021082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27909184357 : Int) * (27909184357 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (778922571473013503449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G021082P00AtanDown * q11EdgeS005G021082P00AtanDown) = N3.frac (778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P00AtanDown ^ 2) = (q11EdgeS005G021082P00AtanDown * q11EdgeS005G021082P00AtanDown) := pow_two q11EdgeS005G021082P00AtanDown
  have hBridge10 : (q11EdgeS005G021082P00AtanDown ^ 2) = N3.frac (778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (778922571473013503449 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (778922571473013503449 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P00AtanP0 * (q11EdgeS005G021082P00AtanDown ^ 2)) = N3.frac (778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (778922571473013503449 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (778922571473013503449 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P00AtanP0 * (q11EdgeS005G021082P00AtanDown ^ 2)) = q11EdgeS005G021082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P00AtanDown ^ 2) 0 q11EdgeS005G021082P00AtanP0 q11EdgeS005G021082P00AtanP1 q11EdgeS005G021082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fda08df6fdb820eb : q11EdgeS005G021082P00AtanP2 = N3.frac (606720372350131829672166669203097134895601) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G021082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P00AtanP2_exact : (q11EdgeS005G021082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G021082P00AtanP2 := by
  have hBridge1 : q11EdgeS005G021082P00AtanP2 = N3.frac (606720372350131829672166669203097134895601) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_fda08df6fdb820eb
  have hBridge2 : q11EdgeS005G021082P00AtanP1 = N3.frac (778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d52ed379c5c03852
  have hBridge3 : q11EdgeS005G021082P00AtanDown = N3.frac (27909184357) (274877906944) := by simp only [q11EdgeS005G021082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27909184357 : Int) * (27909184357 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (778922571473013503449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G021082P00AtanDown * q11EdgeS005G021082P00AtanDown) = N3.frac (778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P00AtanDown ^ 2) = (q11EdgeS005G021082P00AtanDown * q11EdgeS005G021082P00AtanDown) := pow_two q11EdgeS005G021082P00AtanDown
  have hBridge10 : (q11EdgeS005G021082P00AtanDown ^ 2) = N3.frac (778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (778922571473013503449 : Int) * (778922571473013503449 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (606720372350131829672166669203097134895601 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P00AtanP1 * (q11EdgeS005G021082P00AtanDown ^ 2)) = N3.frac (606720372350131829672166669203097134895601) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (606720372350131829672166669203097134895601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (606720372350131829672166669203097134895601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P00AtanP1 * (q11EdgeS005G021082P00AtanDown ^ 2)) = q11EdgeS005G021082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P00AtanDown ^ 2) 1 q11EdgeS005G021082P00AtanP1 q11EdgeS005G021082P00AtanP2 q11EdgeS005G021082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fb9c742ca3b946b4 : q11EdgeS005G021082P00AtanP3 = N3.frac (472588192596028925896395795566423030798017376208593381868427849) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G021082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P00AtanP3_exact : (q11EdgeS005G021082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G021082P00AtanP3 := by
  have hBridge1 : q11EdgeS005G021082P00AtanP3 = N3.frac (472588192596028925896395795566423030798017376208593381868427849) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fb9c742ca3b946b4
  have hBridge2 : q11EdgeS005G021082P00AtanP2 = N3.frac (606720372350131829672166669203097134895601) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_fda08df6fdb820eb
  have hBridge3 : q11EdgeS005G021082P00AtanDown = N3.frac (27909184357) (274877906944) := by simp only [q11EdgeS005G021082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27909184357 : Int) * (27909184357 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (778922571473013503449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G021082P00AtanDown * q11EdgeS005G021082P00AtanDown) = N3.frac (778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P00AtanDown ^ 2) = (q11EdgeS005G021082P00AtanDown * q11EdgeS005G021082P00AtanDown) := pow_two q11EdgeS005G021082P00AtanDown
  have hBridge10 : (q11EdgeS005G021082P00AtanDown ^ 2) = N3.frac (778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (606720372350131829672166669203097134895601 : Int) * (778922571473013503449 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (472588192596028925896395795566423030798017376208593381868427849 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P00AtanP2 * (q11EdgeS005G021082P00AtanDown ^ 2)) = N3.frac (472588192596028925896395795566423030798017376208593381868427849) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (472588192596028925896395795566423030798017376208593381868427849 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (472588192596028925896395795566423030798017376208593381868427849 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P00AtanP2 * (q11EdgeS005G021082P00AtanDown ^ 2)) = q11EdgeS005G021082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P00AtanDown ^ 2) 2 q11EdgeS005G021082P00AtanP2 q11EdgeS005G021082P00AtanP3 q11EdgeS005G021082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ab27bd6610fd5ff2 : q11EdgeS005G021082P00AtanP4 = N3.frac (368109610224682612018067497319387206485631215566042814702146020048939949417169151201) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G021082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P00AtanP4_exact : (q11EdgeS005G021082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G021082P00AtanP4 := by
  have hBridge1 : q11EdgeS005G021082P00AtanP4 = N3.frac (368109610224682612018067497319387206485631215566042814702146020048939949417169151201) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ab27bd6610fd5ff2
  have hBridge2 : q11EdgeS005G021082P00AtanP3 = N3.frac (472588192596028925896395795566423030798017376208593381868427849) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fb9c742ca3b946b4
  have hBridge3 : q11EdgeS005G021082P00AtanDown = N3.frac (27909184357) (274877906944) := by simp only [q11EdgeS005G021082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27909184357 : Int) * (27909184357 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (778922571473013503449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G021082P00AtanDown * q11EdgeS005G021082P00AtanDown) = N3.frac (778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P00AtanDown ^ 2) = (q11EdgeS005G021082P00AtanDown * q11EdgeS005G021082P00AtanDown) := pow_two q11EdgeS005G021082P00AtanDown
  have hBridge10 : (q11EdgeS005G021082P00AtanDown ^ 2) = N3.frac (778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (472588192596028925896395795566423030798017376208593381868427849 : Int) * (778922571473013503449 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (368109610224682612018067497319387206485631215566042814702146020048939949417169151201 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P00AtanP3 * (q11EdgeS005G021082P00AtanDown ^ 2)) = N3.frac (368109610224682612018067497319387206485631215566042814702146020048939949417169151201) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (368109610224682612018067497319387206485631215566042814702146020048939949417169151201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (368109610224682612018067497319387206485631215566042814702146020048939949417169151201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P00AtanP3 * (q11EdgeS005G021082P00AtanDown ^ 2)) = q11EdgeS005G021082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P00AtanDown ^ 2) 3 q11EdgeS005G021082P00AtanP3 q11EdgeS005G021082P00AtanP4 q11EdgeS005G021082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f34d421ff919877c : q11EdgeS005G021082P00AtanP5 = N3.frac (286728884180138484197731587828291190013894499636114885676962632573333065586752226707802683612430615992249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G021082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P00AtanP5_exact : (q11EdgeS005G021082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G021082P00AtanP5 := by
  have hBridge1 : q11EdgeS005G021082P00AtanP5 = N3.frac (286728884180138484197731587828291190013894499636114885676962632573333065586752226707802683612430615992249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f34d421ff919877c
  have hBridge2 : q11EdgeS005G021082P00AtanP4 = N3.frac (368109610224682612018067497319387206485631215566042814702146020048939949417169151201) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ab27bd6610fd5ff2
  have hBridge3 : q11EdgeS005G021082P00AtanDown = N3.frac (27909184357) (274877906944) := by simp only [q11EdgeS005G021082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27909184357 : Int) * (27909184357 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (778922571473013503449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G021082P00AtanDown * q11EdgeS005G021082P00AtanDown) = N3.frac (778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P00AtanDown ^ 2) = (q11EdgeS005G021082P00AtanDown * q11EdgeS005G021082P00AtanDown) := pow_two q11EdgeS005G021082P00AtanDown
  have hBridge10 : (q11EdgeS005G021082P00AtanDown ^ 2) = N3.frac (778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (368109610224682612018067497319387206485631215566042814702146020048939949417169151201 : Int) * (778922571473013503449 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (286728884180138484197731587828291190013894499636114885676962632573333065586752226707802683612430615992249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P00AtanP4 * (q11EdgeS005G021082P00AtanDown ^ 2)) = N3.frac (286728884180138484197731587828291190013894499636114885676962632573333065586752226707802683612430615992249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (286728884180138484197731587828291190013894499636114885676962632573333065586752226707802683612430615992249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (286728884180138484197731587828291190013894499636114885676962632573333065586752226707802683612430615992249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P00AtanP4 * (q11EdgeS005G021082P00AtanDown ^ 2)) = q11EdgeS005G021082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P00AtanDown ^ 2) 4 q11EdgeS005G021082P00AtanP4 q11EdgeS005G021082P00AtanP5 q11EdgeS005G021082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_71689dabe6083808 : q11EdgeS005G021082P00AtanP6 = N3.frac (223339599781181329293409817191486222679465890606734771464420366956069142388715067731561499676653677567916212109101866918766801) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G021082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P00AtanP6_exact : (q11EdgeS005G021082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G021082P00AtanP6 := by
  have hBridge1 : q11EdgeS005G021082P00AtanP6 = N3.frac (223339599781181329293409817191486222679465890606734771464420366956069142388715067731561499676653677567916212109101866918766801) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_71689dabe6083808
  have hBridge2 : q11EdgeS005G021082P00AtanP5 = N3.frac (286728884180138484197731587828291190013894499636114885676962632573333065586752226707802683612430615992249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f34d421ff919877c
  have hBridge3 : q11EdgeS005G021082P00AtanDown = N3.frac (27909184357) (274877906944) := by simp only [q11EdgeS005G021082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27909184357 : Int) * (27909184357 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (778922571473013503449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G021082P00AtanDown * q11EdgeS005G021082P00AtanDown) = N3.frac (778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P00AtanDown ^ 2) = (q11EdgeS005G021082P00AtanDown * q11EdgeS005G021082P00AtanDown) := pow_two q11EdgeS005G021082P00AtanDown
  have hBridge10 : (q11EdgeS005G021082P00AtanDown ^ 2) = N3.frac (778922571473013503449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (286728884180138484197731587828291190013894499636114885676962632573333065586752226707802683612430615992249 : Int) * (778922571473013503449 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (223339599781181329293409817191486222679465890606734771464420366956069142388715067731561499676653677567916212109101866918766801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P00AtanP5 * (q11EdgeS005G021082P00AtanDown ^ 2)) = N3.frac (223339599781181329293409817191486222679465890606734771464420366956069142388715067731561499676653677567916212109101866918766801) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (223339599781181329293409817191486222679465890606734771464420366956069142388715067731561499676653677567916212109101866918766801 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (223339599781181329293409817191486222679465890606734771464420366956069142388715067731561499676653677567916212109101866918766801 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P00AtanP5 * (q11EdgeS005G021082P00AtanDown ^ 2)) = q11EdgeS005G021082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P00AtanDown ^ 2) 5 q11EdgeS005G021082P00AtanP5 q11EdgeS005G021082P00AtanP6 q11EdgeS005G021082P00AtanP5_exact hBridge19
def q11EdgeS005G021082P00AtanSeries : QI := ⟨((233123475665806068770722312563035053337828941230021011598374292522454380102233931069366233768000787773004102572663100115946529583428373120432195017343843 : Rat) / (45045 * 2 ^ 494)), ((233123475667944653848846697050650865924105847180748373506923057340464319769898343555864297511218328198641774005543180286272730758293995536167242551295133 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G021082P00AtanShifted : QI := ⟨((233123475665806068770722312563035053337828941230021011598374292522454380102233931069366233768000787773004102572663100115946529583428373120432195017343843 : Rat) / (45045 * 2 ^ 494)), ((233123475667944653848846697050650865924105847180748373506923057340464319769898343555864297511218328198641774005543180286272730758293995536167242551295133 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G021082P00AtanPositive : QI := ⟨((233123475665806068770722312563035053337828941230021011598374292522454380102233931069366233768000787773004102572663100115946529583428373120432195017343843 : Rat) / (45045 * 2 ^ 494)), ((233123475667944653848846697050650865924105847180748373506923057340464319769898343555864297511218328198641774005543180286272730758293995536167242551295133 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G021082P00AtanValue : QI := ⟨((55627736789 : Rat) / 549755813888), ((27813868395 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_034a68a18cd86633 : q11EdgeS005G021082P00AtanSeries.lo = N3.frac (233123475665806068770722312563035053337828941230021011598374292522454380102233931069366233768000787773004102572663100115946529583428373120432195017343843) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G021082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5f0cf46a403a10c2 : q11EdgeS005G021082P00AtanSeries.hi = N3.frac (233123475667944653848846697050650865924105847180748373506923057340464319769898343555864297511218328198641774005543180286272730758293995536167242551295133) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G021082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P00AtanSeries_exact : atser q11EdgeS005G021082P00AtanRatio = q11EdgeS005G021082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G021082P00AtanRatio q11EdgeS005G021082P00AtanDown q11EdgeS005G021082P00AtanUp q11EdgeS005G021082P00AtanH0 q11EdgeS005G021082P00AtanP6 q11EdgeS005G021082P00AtanSeries
    q11EdgeS005G021082P00AtanDown_exact q11EdgeS005G021082P00AtanUp_exact q11EdgeS005G021082P00AtanH0_exact q11EdgeS005G021082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P00AtanDown = N3.frac (27909184357) (274877906944) := by simp only [q11EdgeS005G021082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G021082P00AtanUp = N3.frac (111636737429) (1099511627776) := by simp only [q11EdgeS005G021082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G021082P00AtanH0 = N3.frac (8503854917880497570748539701724348169353867741160951350870138732000383618884534554962173368541963803962848699268468573) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_20a67fd047fa2fa1
  have hBridge7 : q11EdgeS005G021082P00AtanP6 = N3.frac (223339599781181329293409817191486222679465890606734771464420366956069142388715067731561499676653677567916212109101866918766801) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_71689dabe6083808
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (27909184357 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G021082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (27909184357 : Int) * (8503854917880497570748539701724348169353867741160951350870138732000383618884534554962173368541963803962848699268468573 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (237335654648307902396911645023958623854152552359056148460942894237564921814171301590576245704033372095620151526781340440917712561 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G021082P00AtanDown * q11EdgeS005G021082P00AtanH0) = N3.frac (237335654648307902396911645023958623854152552359056148460942894237564921814171301590576245704033372095620151526781340440917712561) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (27909184357 : Int) * (223339599781181329293409817191486222679465890606734771464420366956069142388715067731561499676653677567916212109101866918766801 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (6233226064511586578496099133150856959586768059236555322602770887522524614965532181663891681959123376085008952082039801528742192200131957 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G021082P00AtanDown * q11EdgeS005G021082P00AtanP6) = N3.frac (6233226064511586578496099133150856959586768059236555322602770887522524614965532181663891681959123376085008952082039801528742192200131957) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (6233226064511586578496099133150856959586768059236555322602770887522524614965532181663891681959123376085008952082039801528742192200131957 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (6233226064511586578496099133150856959586768059236555322602770887522524614965532181663891681959123376085008952082039801528742192200131957 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G021082P00AtanDown * q11EdgeS005G021082P00AtanP6) / (13 : Rat)) = N3.frac (6233226064511586578496099133150856959586768059236555322602770887522524614965532181663891681959123376085008952082039801528742192200131957) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((237335654648307902396911645023958623854152552359056148460942894237564921814171301590576245704033372095620151526781340440917712561 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (6233226064511586578496099133150856959586768059236555322602770887522524614965532181663891681959123376085008952082039801528742192200131957 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (233123475665806068770722312563035053337828941230021011598374292522454380102233931069366233768000787773004102572663100115946529583428373120432195017343843 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G021082P00AtanDown * q11EdgeS005G021082P00AtanH0) - ((q11EdgeS005G021082P00AtanDown * q11EdgeS005G021082P00AtanP6) / (13 : Rat))) = N3.frac (233123475665806068770722312563035053337828941230021011598374292522454380102233931069366233768000787773004102572663100115946529583428373120432195017343843) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((237335654648307902396911645023958623854152552359056148460942894237564921814171301590576245704033372095620151526781340440917712561 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (6233226064511586578496099133150856959586768059236555322602770887522524614965532181663891681959123376085008952082039801528742192200131957 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (233123475665849265027349377858024031304821676668750947901024801850840017304484462164947944906019718542360079297659369227984458119252967303824141931805853 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G021082P00AtanDown * q11EdgeS005G021082P00AtanH0) + ((q11EdgeS005G021082P00AtanDown * q11EdgeS005G021082P00AtanP6) / (13 : Rat))) = N3.frac (233123475665849265027349377858024031304821676668750947901024801850840017304484462164947944906019718542360079297659369227984458119252967303824141931805853) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((111636737429 : Int) * 274877906944 - (27909184357 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G021082P00AtanUp - q11EdgeS005G021082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((233123475665849265027349377858024031304821676668750947901024801850840017304484462164947944906019718542360079297659369227984458119252967303824141931805853 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (233123475667944653848846697050650865924105847180748373506923057340464319769898343555864297511218328198641774005543180286272730758293995536167242551295133 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G021082P00AtanDown * q11EdgeS005G021082P00AtanH0) + ((q11EdgeS005G021082P00AtanDown * q11EdgeS005G021082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G021082P00AtanUp - q11EdgeS005G021082P00AtanDown)) = N3.frac (233123475667944653848846697050650865924105847180748373506923057340464319769898343555864297511218328198641774005543180286272730758293995536167242551295133) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G021082P00AtanSeries.lo = N3.frac (233123475665806068770722312563035053337828941230021011598374292522454380102233931069366233768000787773004102572663100115946529583428373120432195017343843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_034a68a18cd86633
  have hBridge52 : q11EdgeS005G021082P00AtanSeries.hi = N3.frac (233123475667944653848846697050650865924105847180748373506923057340464319769898343555864297511218328198641774005543180286272730758293995536167242551295133) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5f0cf46a403a10c2
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (233123475665806068770722312563035053337828941230021011598374292522454380102233931069366233768000787773004102572663100115946529583428373120432195017343843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (233123475665806068770722312563035053337828941230021011598374292522454380102233931069366233768000787773004102572663100115946529583428373120432195017343843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G021082P00AtanDown * q11EdgeS005G021082P00AtanH0) - ((q11EdgeS005G021082P00AtanDown * q11EdgeS005G021082P00AtanP6) / (13 : Rat))) = q11EdgeS005G021082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (233123475667944653848846697050650865924105847180748373506923057340464319769898343555864297511218328198641774005543180286272730758293995536167242551295133 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (233123475667944653848846697050650865924105847180748373506923057340464319769898343555864297511218328198641774005543180286272730758293995536167242551295133 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G021082P00AtanDown * q11EdgeS005G021082P00AtanH0) + ((q11EdgeS005G021082P00AtanDown * q11EdgeS005G021082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G021082P00AtanUp - q11EdgeS005G021082P00AtanDown)) = q11EdgeS005G021082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3be15a27ca362114 : q11EdgeS005G021082P00AtanShifted.lo = N3.frac (233123475665806068770722312563035053337828941230021011598374292522454380102233931069366233768000787773004102572663100115946529583428373120432195017343843) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G021082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b6f74d48e248ef29 : q11EdgeS005G021082P00AtanShifted.hi = N3.frac (233123475667944653848846697050650865924105847180748373506923057340464319769898343555864297511218328198641774005543180286272730758293995536167242551295133) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G021082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P00AtanShifted_exact : atanS q11EdgeS005G021082P00AtanReduced = q11EdgeS005G021082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G021082P00AtanReduced q11EdgeS005G021082P00AtanRatio q11EdgeS005G021082P00AtanIndex q11EdgeS005G021082P00AtanSeries q11EdgeS005G021082P00AtanShifted
    q11EdgeS005G021082P00AtanIndex_exact q11EdgeS005G021082P00AtanRatio_exact q11EdgeS005G021082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P00AtanSeries.lo = N3.frac (233123475665806068770722312563035053337828941230021011598374292522454380102233931069366233768000787773004102572663100115946529583428373120432195017343843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_034a68a18cd86633
  have hBridge5 : q11EdgeS005G021082P00AtanSeries.hi = N3.frac (233123475667944653848846697050650865924105847180748373506923057340464319769898343555864297511218328198641774005543180286272730758293995536167242551295133) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5f0cf46a403a10c2
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (233123475665806068770722312563035053337828941230021011598374292522454380102233931069366233768000787773004102572663100115946529583428373120432195017343843 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (233123475665806068770722312563035053337828941230021011598374292522454380102233931069366233768000787773004102572663100115946529583428373120432195017343843 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G021082P00AtanSeries.lo) = N3.frac (233123475665806068770722312563035053337828941230021011598374292522454380102233931069366233768000787773004102572663100115946529583428373120432195017343843) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (233123475667944653848846697050650865924105847180748373506923057340464319769898343555864297511218328198641774005543180286272730758293995536167242551295133 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (233123475667944653848846697050650865924105847180748373506923057340464319769898343555864297511218328198641774005543180286272730758293995536167242551295133 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G021082P00AtanSeries.hi) = N3.frac (233123475667944653848846697050650865924105847180748373506923057340464319769898343555864297511218328198641774005543180286272730758293995536167242551295133) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G021082P00AtanShifted.lo = N3.frac (233123475665806068770722312563035053337828941230021011598374292522454380102233931069366233768000787773004102572663100115946529583428373120432195017343843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3be15a27ca362114
  have hBridge17 : q11EdgeS005G021082P00AtanShifted.hi = N3.frac (233123475667944653848846697050650865924105847180748373506923057340464319769898343555864297511218328198641774005543180286272730758293995536167242551295133) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b6f74d48e248ef29
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (233123475665806068770722312563035053337828941230021011598374292522454380102233931069366233768000787773004102572663100115946529583428373120432195017343843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (233123475665806068770722312563035053337828941230021011598374292522454380102233931069366233768000787773004102572663100115946529583428373120432195017343843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G021082P00AtanSeries.lo) = q11EdgeS005G021082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (233123475667944653848846697050650865924105847180748373506923057340464319769898343555864297511218328198641774005543180286272730758293995536167242551295133 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (233123475667944653848846697050650865924105847180748373506923057340464319769898343555864297511218328198641774005543180286272730758293995536167242551295133 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G021082P00AtanSeries.hi) = q11EdgeS005G021082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G021082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a937c374b32651be : q11EdgeS005G021082P00AtanPositive.lo = N3.frac (233123475665806068770722312563035053337828941230021011598374292522454380102233931069366233768000787773004102572663100115946529583428373120432195017343843) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G021082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f7d67efaf9fb8c4b : q11EdgeS005G021082P00AtanPositive.hi = N3.frac (233123475667944653848846697050650865924105847180748373506923057340464319769898343555864297511218328198641774005543180286272730758293995536167242551295133) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G021082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P00AtanPositive_exact : atanP q11EdgeS005G021082P00AtanMagnitude = q11EdgeS005G021082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G021082P00AtanMagnitude q11EdgeS005G021082P00AtanReduced q11EdgeS005G021082P00AtanShifted q11EdgeS005G021082P00AtanPositive
    q11EdgeS005G021082P00AtanReduced_exact q11EdgeS005G021082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P00AtanMagnitude = N3.frac (2381938213399275127911) (23459739352850000000000) := by simp only [q11EdgeS005G021082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (2381938213399275127911 : Int) * 1 ≤ (1 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G021082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082P00AtanShifted.lo = N3.frac (233123475665806068770722312563035053337828941230021011598374292522454380102233931069366233768000787773004102572663100115946529583428373120432195017343843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3be15a27ca362114
  have hBridge10 : q11EdgeS005G021082P00AtanShifted.hi = N3.frac (233123475667944653848846697050650865924105847180748373506923057340464319769898343555864297511218328198641774005543180286272730758293995536167242551295133) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b6f74d48e248ef29
  have hBridge11 : q11EdgeS005G021082P00AtanPositive.lo = N3.frac (233123475665806068770722312563035053337828941230021011598374292522454380102233931069366233768000787773004102572663100115946529583428373120432195017343843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a937c374b32651be
  have hBridge12 : q11EdgeS005G021082P00AtanPositive.hi = N3.frac (233123475667944653848846697050650865924105847180748373506923057340464319769898343555864297511218328198641774005543180286272730758293995536167242551295133) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f7d67efaf9fb8c4b
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt15 : (233123475665806068770722312563035053337828941230021011598374292522454380102233931069366233768000787773004102572663100115946529583428373120432195017343843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (233123475665806068770722312563035053337828941230021011598374292522454380102233931069366233768000787773004102572663100115946529583428373120432195017343843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G021082P00AtanShifted.lo = q11EdgeS005G021082P00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (233123475667944653848846697050650865924105847180748373506923057340464319769898343555864297511218328198641774005543180286272730758293995536167242551295133 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (233123475667944653848846697050650865924105847180748373506923057340464319769898343555864297511218328198641774005543180286272730758293995536167242551295133 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G021082P00AtanShifted.hi = q11EdgeS005G021082P00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G021082P00AtanValue_exact : atanI q11EdgeS005G021082P00AtanArgument = q11EdgeS005G021082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G021082P00AtanArgument q11EdgeS005G021082P00AtanMagnitude q11EdgeS005G021082P00AtanPositive q11EdgeS005G021082P00AtanValue
    q11EdgeS005G021082P00AtanMagnitude_exact q11EdgeS005G021082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P00AtanArgument = N3.frac (2381938213399275127911) (23459739352850000000000) := by simp only [q11EdgeS005G021082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 23459739352850000000000 ≤ (2381938213399275127911 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G021082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082P00AtanPositive.lo = N3.frac (233123475665806068770722312563035053337828941230021011598374292522454380102233931069366233768000787773004102572663100115946529583428373120432195017343843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a937c374b32651be
  have hBridge10 : q11EdgeS005G021082P00AtanPositive.hi = N3.frac (233123475667944653848846697050650865924105847180748373506923057340464319769898343555864297511218328198641774005543180286272730758293995536167242551295133) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f7d67efaf9fb8c4b
  have hInt11 : 0 < ((45045 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (111255473578 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) ≤ (233123475665806068770722312563035053337828941230021011598374292522454380102233931069366233768000787773004102572663100115946529583428373120432195017343843 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 81930040328948680466879680811570432911374935919084569103135987499927504911244873109203250668305160269940521553578351515772800742873372978534149760483328 rfl
  have hInt13 : (233123475665806068770722312563035053337828941230021011598374292522454380102233931069366233768000787773004102572663100115946529583428373120432195017343843 : Int) * 1099511627776 < ((111255473578 : Int)+1) * ((45045 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2221974333619203046638497348775917126644853829143569390932408694935859164761388960089498332282012851587273395423389514087511438649461119679078092821757951 rfl
  have hBridge14 : (rdn q11EdgeS005G021082P00AtanPositive.lo) = N3.frac (111255473578) 1099511627776 := root129_rdn_cert (111255473578 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((45045 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt16 : ((111255473580 : Int)-1) * ((45045 * 2 ^ 494 : Nat) : Int) < (233123475667944653848846697050650865924105847180748373506923057340464319769898343555864297511218328198641774005543180286272730758293995536167242551295133 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 129424826766803070338048461278352174716248714107141063991900470005391480374796728087827220785947148364957880457351272591432681738774389908439400173273087 rfl
  have hInt17 : (233123475667944653848846697050650865924105847180748373506923057340464319769898343555864297511218328198641774005543180286272730758293995536167242551295133 : Int) * 1099511627776 ≤ (111255473580 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2174479547181348656767328568309135384839980050955512896043644212430395189297837105110874362164370863492256036519616593011851557653560102749172842408968192 rfl
  have hBridge18 : (rup q11EdgeS005G021082P00AtanPositive.hi) = N3.frac (111255473580) 1099511627776 := root129_rup_cert (111255473580 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G021082P00AtanValue.lo = N3.frac (55627736789) (549755813888) := by simp only [q11EdgeS005G021082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G021082P00AtanValue.hi = N3.frac (27813868395) (274877906944) := by simp only [q11EdgeS005G021082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (111255473578 : Int) * 549755813888 = (55627736789 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G021082P00AtanPositive.lo) = q11EdgeS005G021082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (111255473580 : Int) * 274877906944 = (27813868395 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G021082P00AtanPositive.hi) = q11EdgeS005G021082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G021082P00 : EV := ⟨⟨((-10147518165 : Rat) / 1099511627776), ((-5073759081 : Rat) / 549755813888)⟩, ⟨((-26741477933 : Rat) / 274877906944), ((-213931823461 : Rat) / 2199023255552)⟩, ⟨((55627736789 : Rat) / 549755813888), ((27813868395 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G021082P00AtU_exact : edge q11EdgeS005G021082P00U q11EdgeS005G021082Y = q11EdgeS005G021082P00 := by
  refine q11Edge082_exact q11EdgeS005G021082P00U q11EdgeS005G021082Y q11EdgeS005G021082P00LogArgument q11EdgeS005G021082P00AtanArgument q11EdgeS005G021082P00LogValue q11EdgeS005G021082P00AtanValue q11EdgeS005G021082P00
    q11EdgeS005G021082P00LogArgument_exact q11EdgeS005G021082P00AtanArgument_exact q11EdgeS005G021082P00LogValue_exact q11EdgeS005G021082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P00U = N3.frac (2381938213399275127911) (25989659636683470445000) := by simp only [q11EdgeS005G021082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 25989659636683470445000 ≤ (2381938213399275127911 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G021082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (5197931927336694089 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 5197931927336694089 ≤ (4691947870570000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G021082P00LogValue.lo = N3.frac (-26741477933) (137438953472) := by simp only [q11EdgeS005G021082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G021082P00LogValue.hi = N3.frac (-213931823461) (1099511627776) := by simp only [q11EdgeS005G021082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-26741477933 : Int) * (274877906944 : Int) = (-26741477933 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P00LogValue.lo) = N3.frac (-26741477933) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-213931823461 : Int) * (2199023255552 : Int) = (-213931823461 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P00LogValue.hi) = N3.frac (-213931823461) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G021082P00AtanValue.lo = N3.frac (55627736789) (549755813888) := by simp only [q11EdgeS005G021082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G021082P00AtanValue.hi = N3.frac (27813868395) (274877906944) := by simp only [q11EdgeS005G021082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-26741477933 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-301619384877 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P00LogValue.lo) - (1 : Rat)) = N3.frac (-301619384877) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (7143983243118511837763684270080000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2381938213399275127911 : Int) * (-301619384877 : Int) * (7143983243118511837763684270080000 : Int) = (-718438738740509723278201314001947 : Int) * 25989659636683470445000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P00LogValue.lo) - (1 : Rat))) = N3.frac (-718438738740509723278201314001947) (7143983243118511837763684270080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (22324947634745349493011513344 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (4691947870570000000 : Int) * (55627736789 : Int) * (22324947634745349493011513344 : Int) = (2039081571654507807810390625 : Int) * 5197931927336694089 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G021082Y * q11EdgeS005G021082P00AtanValue.lo) = N3.frac (2039081571654507807810390625) (22324947634745349493011513344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (7143983243118511837763684270080000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (22324947634745349493011513344 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (7143983243118511837763684270080000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-718438738740509723278201314001947 : Int) * 22324947634745349493011513344 + (2039081571654507807810390625 : Int) * 7143983243118511837763684270080000) * (7143983243118511837763684270080000 : Int) = (-65932635811067224778876314001947 : Int) * 7143983243118511837763684270080000 * 22324947634745349493011513344 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P00AtanValue.lo)) = N3.frac (-65932635811067224778876314001947) (7143983243118511837763684270080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-213931823461 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2412955079013 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P00LogValue.hi) - (1 : Rat)) = N3.frac (-2412955079013) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (57151865944948094702109474160640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (2381938213399275127911 : Int) * (-2412955079013 : Int) * (57151865944948094702109474160640000 : Int) = (-5747509909916931971585412686631843 : Int) * 25989659636683470445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P00LogValue.hi) - (1 : Rat))) = N3.frac (-5747509909916931971585412686631843) (57151865944948094702109474160640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (11162473817372674746505756672 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (4691947870570000000 : Int) * (27813868395 : Int) * (11162473817372674746505756672 : Int) = (1019540785845581825274609375 : Int) * 5197931927336694089 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G021082Y * q11EdgeS005G021082P00AtanValue.hi) = N3.frac (1019540785845581825274609375) (11162473817372674746505756672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (57151865944948094702109474160640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (11162473817372674746505756672 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (57151865944948094702109474160640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-5747509909916931971585412686631843 : Int) * 11162473817372674746505756672 + (1019540785845581825274609375 : Int) * 57151865944948094702109474160640000) * (57151865944948094702109474160640000 : Int) = (-527461086387553026179412686631843 : Int) * 57151865944948094702109474160640000 * 11162473817372674746505756672 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P00AtanValue.hi)) = N3.frac (-527461086387553026179412686631843) (57151865944948094702109474160640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (7143983243118511837763684270080000 : Nat) := by decide +kernel
  have hInt79 : (-10147518165 : Int) * 7143983243118511837763684270080000 ≤ (-65932635811067224778876314001947 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-65932635811067224778876314001947 : Int) * 1099511627776 < ((-10147518165 : Int)+1) * 7143983243118511837763684270080000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P00AtanValue.lo))) = N3.frac (-10147518165) 1099511627776 := root129_rdn_cert (-10147518165 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (57151865944948094702109474160640000 : Nat) := by decide +kernel
  have hInt83 : ((-10147518162 : Int)-1) * 57151865944948094702109474160640000 < (-527461086387553026179412686631843 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-527461086387553026179412686631843 : Int) * 1099511627776 ≤ (-10147518162 : Int) * 57151865944948094702109474160640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P00AtanValue.hi))) = N3.frac (-10147518162) 1099511627776 := root129_rup_cert (-10147518162 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G021082P00.g.lo = N3.frac (-10147518165) (1099511627776) := by simp only [q11EdgeS005G021082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-10147518165 : Int) * 1099511627776 = (-10147518165 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P00AtanValue.lo))) = q11EdgeS005G021082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G021082P00.g.hi = N3.frac (-5073759081) (549755813888) := by simp only [q11EdgeS005G021082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-10147518162 : Int) * 549755813888 = (-5073759081 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P00AtanValue.hi))) = q11EdgeS005G021082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G021082P00.l.lo = N3.frac (-26741477933) (274877906944) := by simp only [q11EdgeS005G021082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-26741477933 : Int) * 274877906944 = (-26741477933 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P00LogValue.lo) = q11EdgeS005G021082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G021082P00.l.hi = N3.frac (-213931823461) (2199023255552) := by simp only [q11EdgeS005G021082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-213931823461 : Int) * 2199023255552 = (-213931823461 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P00LogValue.hi) = q11EdgeS005G021082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G021082P00.a.lo = N3.frac (55627736789) (549755813888) := by simp only [q11EdgeS005G021082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (55627736789 : Int) * 549755813888 = (55627736789 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G021082P00AtanValue.lo = q11EdgeS005G021082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G021082P00.a.hi = N3.frac (27813868395) (274877906944) := by simp only [q11EdgeS005G021082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (27813868395 : Int) * 274877906944 = (27813868395 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G021082P00AtanValue.hi = q11EdgeS005G021082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G021082P00_exact : edge (q11EdgeS005G021082X - pinnedEdge 0) q11EdgeS005G021082Y = q11EdgeS005G021082P00 := by
  rw [q11EdgeS005G021082P00U_exact]
  exact q11EdgeS005G021082P00AtU_exact

end Li2Lean.P0.Q11Data
end
