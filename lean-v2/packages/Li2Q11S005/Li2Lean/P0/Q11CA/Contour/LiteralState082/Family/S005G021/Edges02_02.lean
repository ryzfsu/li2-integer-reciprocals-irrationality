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

def q11EdgeS005G021082P02U : Rat := ((-4115476695771592483339 : Rat) / 25989659636683470445000)
def q11EdgeS005G021082P02LogArgument : Rat := ((567296518937098001595155515529555244992588921 : Rat) / 675462408030653980970098047889188498025000000)
def q11EdgeS005G021082P02AtanArgument : Rat := ((-4115476695771592483339 : Rat) / 23459739352850000000000)
theorem q11EdgeS005G021082P02U_exact : q11EdgeS005G021082X - pinnedEdge 2 = q11EdgeS005G021082P02U := by
  have hBridge1 : q11EdgeS005G021082X = N3.frac (8879353122570142739161) (25989659636683470445000) := by simp only [q11EdgeS005G021082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((8879353122570142739161 : Int) * 32 - (16 : Int) * 25989659636683470445000) * (25989659636683470445000 : Int) = (-4115476695771592483339 : Int) * 25989659636683470445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G021082X - pinnedEdge 2) = N3.frac (-4115476695771592483339) (25989659636683470445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G021082P02U = N3.frac (-4115476695771592483339) (25989659636683470445000) := by simp only [q11EdgeS005G021082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-4115476695771592483339 : Int) * 25989659636683470445000 = (-4115476695771592483339 : Int) * 25989659636683470445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G021082X - pinnedEdge 2) = q11EdgeS005G021082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G021082P02LogArgument_exact : q11EdgeS005G021082P02U ^ 2 + q11EdgeS005G021082Y ^ 2 = q11EdgeS005G021082P02LogArgument := by
  have hBridge1 : q11EdgeS005G021082P02U = N3.frac (-4115476695771592483339) (25989659636683470445000) := by simp only [q11EdgeS005G021082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-4115476695771592483339 : Int) * (-4115476695771592483339 : Int) * (675462408030653980970098047889188498025000000 : Int) = (16937148433439064792033015529555244992588921 : Int) * 25989659636683470445000 * 25989659636683470445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P02U * q11EdgeS005G021082P02U) = N3.frac (16937148433439064792033015529555244992588921) (675462408030653980970098047889188498025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P02U ^ 2) = (q11EdgeS005G021082P02U * q11EdgeS005G021082P02U) := pow_two q11EdgeS005G021082P02U
  have hBridge8 : (q11EdgeS005G021082P02U ^ 2) = N3.frac (16937148433439064792033015529555244992588921) (675462408030653980970098047889188498025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((16937148433439064792033015529555244992588921 : Int) * 27018496321226159238803921915567539921 + (22014374820146357472124900000000000000 : Int) * 675462408030653980970098047889188498025000000) * (675462408030653980970098047889188498025000000 : Int) = (567296518937098001595155515529555244992588921 : Int) * 675462408030653980970098047889188498025000000 * 27018496321226159238803921915567539921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G021082P02U ^ 2) + (q11EdgeS005G021082Y ^ 2)) = N3.frac (567296518937098001595155515529555244992588921) (675462408030653980970098047889188498025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G021082P02LogArgument = N3.frac (567296518937098001595155515529555244992588921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (567296518937098001595155515529555244992588921 : Int) * 675462408030653980970098047889188498025000000 = (567296518937098001595155515529555244992588921 : Int) * 675462408030653980970098047889188498025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G021082P02U ^ 2) + (q11EdgeS005G021082Y ^ 2)) = q11EdgeS005G021082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G021082P02AtanArgument_exact : q11EdgeS005G021082P02U / q11EdgeS005G021082Y = q11EdgeS005G021082P02AtanArgument := by
  have hBridge1 : q11EdgeS005G021082P02U = N3.frac (-4115476695771592483339) (25989659636683470445000) := by simp only [q11EdgeS005G021082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082Y = N3.frac (4691947870570000000) (5197931927336694089) := by simp only [q11EdgeS005G021082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4691947870570000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-4115476695771592483339 : Int) * 5197931927336694089 * (23459739352850000000000 : Int) = (-4115476695771592483339 : Int) * 25989659636683470445000 * (4691947870570000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P02U / q11EdgeS005G021082Y) = N3.frac (-4115476695771592483339) (23459739352850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G021082P02AtanArgument = N3.frac (-4115476695771592483339) (23459739352850000000000) := by simp only [q11EdgeS005G021082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-4115476695771592483339 : Int) * 23459739352850000000000 = (-4115476695771592483339 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G021082P02U / q11EdgeS005G021082Y) = q11EdgeS005G021082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G021082P02LogK : Int := 0
def q11EdgeS005G021082P02LogDown : Rat := ((923440167139 : Rat) / 1099511627776)
def q11EdgeS005G021082P02LogUp : Rat := ((230860041785 : Rat) / 274877906944)
def q11EdgeS005G021082P02LogY : Rat := ((-176071460637 : Rat) / 2022951794915)
theorem q11EdgeS005G021082P02LogK_exact : logRed q11EdgeS005G021082P02LogArgument = q11EdgeS005G021082P02LogK := by
  have hBridge1 : q11EdgeS005G021082P02LogArgument = N3.frac (567296518937098001595155515529555244992588921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (675462408030653980970098047889188498025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (32061992786850551940208646287334818855649481 : Int) * 567296518937098001595155515529555244992588921 + (-26927711567541775192047012830180898401501804 : Int) * 675462408030653980970098047889188498025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G021082P02LogArgument.num = (567296518937098001595155515529555244992588921 : Int) ∧ q11EdgeS005G021082P02LogArgument.den = (675462408030653980970098047889188498025000000 : Nat) := N3.canonical hInt2 (32061992786850551940208646287334818855649481) (-26927711567541775192047012830180898401501804) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 567296518937098001595155515529555244992588921 := by decide +kernel
  have hInt6 : (567296518937098001595155515529555244992588921 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 567296518937098001595155515529555244992588921 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (567296518937098001595155515529555244992588921 : Int) * 1 * (675462408030653980970098047889188498025000000 : Int) = (567296518937098001595155515529555244992588921 : Int) * 675462408030653980970098047889188498025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082P02LogArgument / pow2z (0 : Int)) = N3.frac (567296518937098001595155515529555244992588921) (675462408030653980970098047889188498025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (567296518937098001595155515529555244992588921 : Int) * 3 ≤ (4 : Int) * 675462408030653980970098047889188498025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G021082P02LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (675462408030653980970098047889188498025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 675462408030653980970098047889188498025000000 ≤ (567296518937098001595155515529555244992588921 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G021082P02LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 148 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G021082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G021082P02LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 567296518937098001595155515529555244992588921 : Int) - (Nat.log2 675462408030653980970098047889188498025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G021082P02LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G021082P02LogDown_exact : rdn (q11EdgeS005G021082P02LogArgument / pow2z q11EdgeS005G021082P02LogK) = q11EdgeS005G021082P02LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G021082P02LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G021082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G021082P02LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P02LogArgument = N3.frac (567296518937098001595155515529555244992588921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (567296518937098001595155515529555244992588921 : Int) * 1 * (675462408030653980970098047889188498025000000 : Int) = (567296518937098001595155515529555244992588921 : Int) * 675462408030653980970098047889188498025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P02LogArgument / pow2z q11EdgeS005G021082P02LogK) = N3.frac (567296518937098001595155515529555244992588921) (675462408030653980970098047889188498025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (675462408030653980970098047889188498025000000 : Nat) := by decide +kernel
  have hInt17 : (923440167139 : Int) * 675462408030653980970098047889188498025000000 ≤ (567296518937098001595155515529555244992588921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (567296518937098001595155515529555244992588921 : Int) * 1099511627776 < ((923440167139 : Int)+1) * 675462408030653980970098047889188498025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G021082P02LogArgument / pow2z q11EdgeS005G021082P02LogK)) = N3.frac (923440167139) 1099511627776 := root129_rdn_cert (923440167139 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G021082P02LogDown = N3.frac (923440167139) (1099511627776) := by simp only [q11EdgeS005G021082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (923440167139 : Int) * 1099511627776 = (923440167139 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G021082P02LogArgument / pow2z q11EdgeS005G021082P02LogK)) = q11EdgeS005G021082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G021082P02LogUp_exact : rup (q11EdgeS005G021082P02LogArgument / pow2z q11EdgeS005G021082P02LogK) = q11EdgeS005G021082P02LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G021082P02LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G021082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G021082P02LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P02LogArgument = N3.frac (567296518937098001595155515529555244992588921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (567296518937098001595155515529555244992588921 : Int) * 1 * (675462408030653980970098047889188498025000000 : Int) = (567296518937098001595155515529555244992588921 : Int) * 675462408030653980970098047889188498025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P02LogArgument / pow2z q11EdgeS005G021082P02LogK) = N3.frac (567296518937098001595155515529555244992588921) (675462408030653980970098047889188498025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (675462408030653980970098047889188498025000000 : Nat) := by decide +kernel
  have hInt17 : ((923440167140 : Int)-1) * 675462408030653980970098047889188498025000000 < (567296518937098001595155515529555244992588921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (567296518937098001595155515529555244992588921 : Int) * 1099511627776 ≤ (923440167140 : Int) * 675462408030653980970098047889188498025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G021082P02LogArgument / pow2z q11EdgeS005G021082P02LogK)) = N3.frac (923440167140) 1099511627776 := root129_rup_cert (923440167140 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G021082P02LogUp = N3.frac (230860041785) (274877906944) := by simp only [q11EdgeS005G021082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (923440167140 : Int) * 274877906944 = (230860041785 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G021082P02LogArgument / pow2z q11EdgeS005G021082P02LogK)) = q11EdgeS005G021082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G021082P02LogY_exact : logCoordinate q11EdgeS005G021082P02LogDown = q11EdgeS005G021082P02LogY := by
  have hBridge1 : q11EdgeS005G021082P02LogDown = N3.frac (923440167139) (1099511627776) := by simp only [q11EdgeS005G021082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((923440167139 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-176071460637 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G021082P02LogDown - (1 : Rat)) = N3.frac (-176071460637) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((923440167139 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2022951794915 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G021082P02LogDown + (1 : Rat)) = N3.frac (2022951794915) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2022951794915 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2022951794915 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-176071460637 : Int) * 1099511627776 * (2022951794915 : Int) = (-176071460637 : Int) * 1099511627776 * (2022951794915 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G021082P02LogDown - (1 : Rat)) / (q11EdgeS005G021082P02LogDown + (1 : Rat))) = N3.frac (-176071460637) (2022951794915) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G021082P02LogDown = ((q11EdgeS005G021082P02LogDown - (1 : Rat)) / (q11EdgeS005G021082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G021082P02LogDown = N3.frac (-176071460637) (2022951794915) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G021082P02LogY = N3.frac (-176071460637) (2022951794915) := by simp only [q11EdgeS005G021082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2022951794915 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2022951794915 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-176071460637 : Int) * 2022951794915 = (-176071460637 : Int) * 2022951794915 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G021082P02LogDown = q11EdgeS005G021082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G021082P02LogH0 : Rat := ((88602573684561763901939751840766817403049521904058671441953695135310006635216355122775462495975617988515119459832034400207868 : Rat) / 88378385934349816248594439114774700256961177882546931357694656642521173896470436695251413410958641364895003463179927470703125)
def q11EdgeS005G021082P02LogH1 : Rat := ((21694777449894080460391190198267553115693580390024303850704991455233837394231726043359570340076803341 : Rat) / 64788250445785846094137684562968930878357771323966955721111400931850041622760139783587807122215234375)
def q11EdgeS005G021082P02LogH2 : Rat := ((1061185778751910890518607015676698949855119031019712097501184301507766494688 : Rat) / 5277204565660199278445232772877668162119836629040295517405170645488856453125)
def q11EdgeS005G021082P02LogH3 : Rat := ((185311316050677775036211757955924761370942021770727 : Rat) / 1289534190360419789626890316247260837187352621948125)
def q11EdgeS005G021082P02LogH4 : Rat := ((45294684043305642182441396 : Rat) / 405141062490432201765865275)
def q11EdgeS005G021082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G021082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G021082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G021082P02LogP1 : Rat := ((31001159250846640445769 : Rat) / 4092333964549820219857225)
def q11EdgeS005G021082P02LogP2 : Rat := ((961071874896354233074268315470911931030001361 : Rat) / 16747197277408049215933640470743647236199384700625)
def q11EdgeS005G021082P02LogP3 : Rat := ((29794342245171637144525307073705908166479894316517920185589716691609 : Rat) / 68535124229353237382405620426982703404153722455068772953313904486868265625)
def q11EdgeS005G021082P02LogP4 : Rat := ((923659148716793561900490573407064770993702694658419464339969103844758188683176263661852321 : Rat) / 280468616648423576165098201571294073066483858545311496628187882821861652046580691703843320875390625)
def q11EdgeS005G021082P02LogP5 : Rat := ((28634504362870757555260042084900010674529697719067750517800539078848913526551508670241809316280589775331687279849 : Rat) / 1147771245900646964267460248243827276064430881591518589060969566785989271382732944094174200142320017725909135885453603515625)
def q11EdgeS005G021082P02LogP6 : Rat := ((887702829822419271676912513344807337929268523024457776992904814548746203901247572401442969740061175173536254570267208231692264411008881 : Rat) / 4697063253132881180212116726310487977395463838692167578502908206581033028689568654469726607076386705644348701593076515474915310396208072695556640625)
theorem q11EdgeS005G021082P02LogH6_exact : hsum (q11EdgeS005G021082P02LogY ^ 2) 6 0 = q11EdgeS005G021082P02LogH6 := by
  have hBridge1 : q11EdgeS005G021082P02LogY = N3.frac (-176071460637) (2022951794915) := by simp only [q11EdgeS005G021082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2022951794915 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2022951794915 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4092333964549820219857225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-176071460637 : Int) * (-176071460637 : Int) * (4092333964549820219857225 : Int) = (31001159250846640445769 : Int) * 2022951794915 * 2022951794915 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P02LogY * q11EdgeS005G021082P02LogY) = N3.frac (31001159250846640445769) (4092333964549820219857225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P02LogY ^ 2) = (q11EdgeS005G021082P02LogY * q11EdgeS005G021082P02LogY) := pow_two q11EdgeS005G021082P02LogY
  have hBridge8 : (q11EdgeS005G021082P02LogY ^ 2) = N3.frac (31001159250846640445769) (4092333964549820219857225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G021082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G021082P02LogH5_exact : hsum (q11EdgeS005G021082P02LogY ^ 2) 5 1 = q11EdgeS005G021082P02LogH5 := by
  have hBridge1 : q11EdgeS005G021082P02LogY = N3.frac (-176071460637) (2022951794915) := by simp only [q11EdgeS005G021082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2022951794915 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2022951794915 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4092333964549820219857225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-176071460637 : Int) * (-176071460637 : Int) * (4092333964549820219857225 : Int) = (31001159250846640445769 : Int) * 2022951794915 * 2022951794915 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P02LogY * q11EdgeS005G021082P02LogY) = N3.frac (31001159250846640445769) (4092333964549820219857225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P02LogY ^ 2) = (q11EdgeS005G021082P02LogY * q11EdgeS005G021082P02LogY) := pow_two q11EdgeS005G021082P02LogY
  have hBridge8 : (q11EdgeS005G021082P02LogY ^ 2) = N3.frac (31001159250846640445769) (4092333964549820219857225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4092333964549820219857225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (31001159250846640445769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4092333964549820219857225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P02LogY ^ 2) * q11EdgeS005G021082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G021082P02LogY ^ 2) * q11EdgeS005G021082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G021082P02LogY ^ 2) * q11EdgeS005G021082P02LogH6)) = q11EdgeS005G021082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P02LogY ^ 2) 5 0 q11EdgeS005G021082P02LogH6 q11EdgeS005G021082P02LogH5 q11EdgeS005G021082P02LogH6_exact hBridge32
theorem q11EdgeS005G021082P02LogH4_exact : hsum (q11EdgeS005G021082P02LogY ^ 2) 4 2 = q11EdgeS005G021082P02LogH4 := by
  have hBridge1 : q11EdgeS005G021082P02LogY = N3.frac (-176071460637) (2022951794915) := by simp only [q11EdgeS005G021082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2022951794915 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2022951794915 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4092333964549820219857225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-176071460637 : Int) * (-176071460637 : Int) * (4092333964549820219857225 : Int) = (31001159250846640445769 : Int) * 2022951794915 * 2022951794915 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P02LogY * q11EdgeS005G021082P02LogY) = N3.frac (31001159250846640445769) (4092333964549820219857225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P02LogY ^ 2) = (q11EdgeS005G021082P02LogY * q11EdgeS005G021082P02LogY) := pow_two q11EdgeS005G021082P02LogY
  have hBridge8 : (q11EdgeS005G021082P02LogY ^ 2) = N3.frac (31001159250846640445769) (4092333964549820219857225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P02LogH4 = N3.frac (45294684043305642182441396) (405141062490432201765865275) := by simp only [q11EdgeS005G021082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4092333964549820219857225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (45015673610048022418429475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (31001159250846640445769 : Int) * (1 : Int) * (45015673610048022418429475 : Int) = (31001159250846640445769 : Int) * 4092333964549820219857225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P02LogY ^ 2) * q11EdgeS005G021082P02LogH5) = N3.frac (31001159250846640445769) (45015673610048022418429475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (45015673610048022418429475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (405141062490432201765865275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 45015673610048022418429475 + (31001159250846640445769 : Int) * 9) * (405141062490432201765865275 : Int) = (45294684043305642182441396 : Int) * 9 * 45015673610048022418429475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G021082P02LogY ^ 2) * q11EdgeS005G021082P02LogH5)) = N3.frac (45294684043305642182441396) (405141062490432201765865275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (405141062490432201765865275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (405141062490432201765865275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (45294684043305642182441396 : Int) * 405141062490432201765865275 = (45294684043305642182441396 : Int) * 405141062490432201765865275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G021082P02LogY ^ 2) * q11EdgeS005G021082P02LogH5)) = q11EdgeS005G021082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P02LogY ^ 2) 4 1 q11EdgeS005G021082P02LogH5 q11EdgeS005G021082P02LogH4 q11EdgeS005G021082P02LogH5_exact hBridge32
theorem q11EdgeS005G021082P02LogH3_exact : hsum (q11EdgeS005G021082P02LogY ^ 2) 3 3 = q11EdgeS005G021082P02LogH3 := by
  have hBridge1 : q11EdgeS005G021082P02LogY = N3.frac (-176071460637) (2022951794915) := by simp only [q11EdgeS005G021082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2022951794915 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2022951794915 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4092333964549820219857225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-176071460637 : Int) * (-176071460637 : Int) * (4092333964549820219857225 : Int) = (31001159250846640445769 : Int) * 2022951794915 * 2022951794915 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P02LogY * q11EdgeS005G021082P02LogY) = N3.frac (31001159250846640445769) (4092333964549820219857225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P02LogY ^ 2) = (q11EdgeS005G021082P02LogY * q11EdgeS005G021082P02LogY) := pow_two q11EdgeS005G021082P02LogY
  have hBridge8 : (q11EdgeS005G021082P02LogY ^ 2) = N3.frac (31001159250846640445769) (4092333964549820219857225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P02LogH3 = N3.frac (185311316050677775036211757955924761370942021770727) (1289534190360419789626890316247260837187352621948125) := by simp only [q11EdgeS005G021082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P02LogH4 = N3.frac (45294684043305642182441396) (405141062490432201765865275) := by simp only [q11EdgeS005G021082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4092333964549820219857225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (405141062490432201765865275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (184219170051488541375270045178180119598193231706875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (31001159250846640445769 : Int) * (45294684043305642182441396 : Int) * (184219170051488541375270045178180119598193231706875 : Int) = (156020857027033380134530396820663110392684294836 : Int) * 4092333964549820219857225 * 405141062490432201765865275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P02LogY ^ 2) * q11EdgeS005G021082P02LogH4) = N3.frac (156020857027033380134530396820663110392684294836) (184219170051488541375270045178180119598193231706875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (184219170051488541375270045178180119598193231706875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1289534190360419789626890316247260837187352621948125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 184219170051488541375270045178180119598193231706875 + (156020857027033380134530396820663110392684294836 : Int) * 7) * (1289534190360419789626890316247260837187352621948125 : Int) = (185311316050677775036211757955924761370942021770727 : Int) * 7 * 184219170051488541375270045178180119598193231706875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G021082P02LogY ^ 2) * q11EdgeS005G021082P02LogH4)) = N3.frac (185311316050677775036211757955924761370942021770727) (1289534190360419789626890316247260837187352621948125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1289534190360419789626890316247260837187352621948125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1289534190360419789626890316247260837187352621948125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (185311316050677775036211757955924761370942021770727 : Int) * 1289534190360419789626890316247260837187352621948125 = (185311316050677775036211757955924761370942021770727 : Int) * 1289534190360419789626890316247260837187352621948125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G021082P02LogY ^ 2) * q11EdgeS005G021082P02LogH4)) = q11EdgeS005G021082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P02LogY ^ 2) 3 2 q11EdgeS005G021082P02LogH4 q11EdgeS005G021082P02LogH3 q11EdgeS005G021082P02LogH4_exact hBridge32
theorem q11EdgeS005G021082P02LogH2_exact : hsum (q11EdgeS005G021082P02LogY ^ 2) 2 4 = q11EdgeS005G021082P02LogH2 := by
  have hBridge1 : q11EdgeS005G021082P02LogY = N3.frac (-176071460637) (2022951794915) := by simp only [q11EdgeS005G021082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2022951794915 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2022951794915 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4092333964549820219857225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-176071460637 : Int) * (-176071460637 : Int) * (4092333964549820219857225 : Int) = (31001159250846640445769 : Int) * 2022951794915 * 2022951794915 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P02LogY * q11EdgeS005G021082P02LogY) = N3.frac (31001159250846640445769) (4092333964549820219857225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P02LogY ^ 2) = (q11EdgeS005G021082P02LogY * q11EdgeS005G021082P02LogY) := pow_two q11EdgeS005G021082P02LogY
  have hBridge8 : (q11EdgeS005G021082P02LogY ^ 2) = N3.frac (31001159250846640445769) (4092333964549820219857225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P02LogH2 = N3.frac (1061185778751910890518607015676698949855119031019712097501184301507766494688) (5277204565660199278445232772877668162119836629040295517405170645488856453125) := by simp only [q11EdgeS005G021082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P02LogH3 = N3.frac (185311316050677775036211757955924761370942021770727) (1289534190360419789626890316247260837187352621948125) := by simp only [q11EdgeS005G021082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4092333964549820219857225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1289534190360419789626890316247260837187352621948125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5277204565660199278445232772877668162119836629040295517405170645488856453125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (31001159250846640445769 : Int) * (185311316050677775036211757955924761370942021770727 : Int) * (5277204565660199278445232772877668162119836629040295517405170645488856453125 : Int) = (5744865619871034829560461101165317431151705211652994020150172409995204063 : Int) * 4092333964549820219857225 * 1289534190360419789626890316247260837187352621948125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P02LogY ^ 2) * q11EdgeS005G021082P02LogH3) = N3.frac (5744865619871034829560461101165317431151705211652994020150172409995204063) (5277204565660199278445232772877668162119836629040295517405170645488856453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5277204565660199278445232772877668162119836629040295517405170645488856453125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5277204565660199278445232772877668162119836629040295517405170645488856453125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5277204565660199278445232772877668162119836629040295517405170645488856453125 + (5744865619871034829560461101165317431151705211652994020150172409995204063 : Int) * 5) * (5277204565660199278445232772877668162119836629040295517405170645488856453125 : Int) = (1061185778751910890518607015676698949855119031019712097501184301507766494688 : Int) * 5 * 5277204565660199278445232772877668162119836629040295517405170645488856453125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G021082P02LogY ^ 2) * q11EdgeS005G021082P02LogH3)) = N3.frac (1061185778751910890518607015676698949855119031019712097501184301507766494688) (5277204565660199278445232772877668162119836629040295517405170645488856453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5277204565660199278445232772877668162119836629040295517405170645488856453125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5277204565660199278445232772877668162119836629040295517405170645488856453125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1061185778751910890518607015676698949855119031019712097501184301507766494688 : Int) * 5277204565660199278445232772877668162119836629040295517405170645488856453125 = (1061185778751910890518607015676698949855119031019712097501184301507766494688 : Int) * 5277204565660199278445232772877668162119836629040295517405170645488856453125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G021082P02LogY ^ 2) * q11EdgeS005G021082P02LogH3)) = q11EdgeS005G021082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P02LogY ^ 2) 2 3 q11EdgeS005G021082P02LogH3 q11EdgeS005G021082P02LogH2 q11EdgeS005G021082P02LogH3_exact hBridge32
theorem q11EdgeS005G021082P02LogH1_exact : hsum (q11EdgeS005G021082P02LogY ^ 2) 1 5 = q11EdgeS005G021082P02LogH1 := by
  have hBridge1 : q11EdgeS005G021082P02LogY = N3.frac (-176071460637) (2022951794915) := by simp only [q11EdgeS005G021082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2022951794915 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2022951794915 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4092333964549820219857225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-176071460637 : Int) * (-176071460637 : Int) * (4092333964549820219857225 : Int) = (31001159250846640445769 : Int) * 2022951794915 * 2022951794915 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P02LogY * q11EdgeS005G021082P02LogY) = N3.frac (31001159250846640445769) (4092333964549820219857225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P02LogY ^ 2) = (q11EdgeS005G021082P02LogY * q11EdgeS005G021082P02LogY) := pow_two q11EdgeS005G021082P02LogY
  have hBridge8 : (q11EdgeS005G021082P02LogY ^ 2) = N3.frac (31001159250846640445769) (4092333964549820219857225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P02LogH1 = N3.frac (21694777449894080460391190198267553115693580390024303850704991455233837394231726043359570340076803341) (64788250445785846094137684562968930878357771323966955721111400931850041622760139783587807122215234375) := by simp only [q11EdgeS005G021082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P02LogH2 = N3.frac (1061185778751910890518607015676698949855119031019712097501184301507766494688) (5277204565660199278445232772877668162119836629040295517405170645488856453125) := by simp only [q11EdgeS005G021082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4092333964549820219857225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5277204565660199278445232772877668162119836629040295517405170645488856453125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (21596083481928615364712561520989643626119257107988985240370466977283347207586713261195935707405078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (31001159250846640445769 : Int) * (1061185778751910890518607015676698949855119031019712097501184301507766494688 : Int) * (21596083481928615364712561520989643626119257107988985240370466977283347207586713261195935707405078125 : Int) = (32897989321821698559542892425969829858107760678439536778174825983496728881670927387878210890575072 : Int) * 4092333964549820219857225 * 5277204565660199278445232772877668162119836629040295517405170645488856453125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P02LogY ^ 2) * q11EdgeS005G021082P02LogH2) = N3.frac (32897989321821698559542892425969829858107760678439536778174825983496728881670927387878210890575072) (21596083481928615364712561520989643626119257107988985240370466977283347207586713261195935707405078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (21596083481928615364712561520989643626119257107988985240370466977283347207586713261195935707405078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (64788250445785846094137684562968930878357771323966955721111400931850041622760139783587807122215234375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 21596083481928615364712561520989643626119257107988985240370466977283347207586713261195935707405078125 + (32897989321821698559542892425969829858107760678439536778174825983496728881670927387878210890575072 : Int) * 3) * (64788250445785846094137684562968930878357771323966955721111400931850041622760139783587807122215234375 : Int) = (21694777449894080460391190198267553115693580390024303850704991455233837394231726043359570340076803341 : Int) * 3 * 21596083481928615364712561520989643626119257107988985240370466977283347207586713261195935707405078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G021082P02LogY ^ 2) * q11EdgeS005G021082P02LogH2)) = N3.frac (21694777449894080460391190198267553115693580390024303850704991455233837394231726043359570340076803341) (64788250445785846094137684562968930878357771323966955721111400931850041622760139783587807122215234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (64788250445785846094137684562968930878357771323966955721111400931850041622760139783587807122215234375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (64788250445785846094137684562968930878357771323966955721111400931850041622760139783587807122215234375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (21694777449894080460391190198267553115693580390024303850704991455233837394231726043359570340076803341 : Int) * 64788250445785846094137684562968930878357771323966955721111400931850041622760139783587807122215234375 = (21694777449894080460391190198267553115693580390024303850704991455233837394231726043359570340076803341 : Int) * 64788250445785846094137684562968930878357771323966955721111400931850041622760139783587807122215234375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G021082P02LogY ^ 2) * q11EdgeS005G021082P02LogH2)) = q11EdgeS005G021082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P02LogY ^ 2) 1 4 q11EdgeS005G021082P02LogH2 q11EdgeS005G021082P02LogH1 q11EdgeS005G021082P02LogH2_exact hBridge32
theorem q11EdgeS005G021082P02LogH0_exact : hsum (q11EdgeS005G021082P02LogY ^ 2) 0 6 = q11EdgeS005G021082P02LogH0 := by
  have hBridge1 : q11EdgeS005G021082P02LogY = N3.frac (-176071460637) (2022951794915) := by simp only [q11EdgeS005G021082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2022951794915 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2022951794915 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4092333964549820219857225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-176071460637 : Int) * (-176071460637 : Int) * (4092333964549820219857225 : Int) = (31001159250846640445769 : Int) * 2022951794915 * 2022951794915 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P02LogY * q11EdgeS005G021082P02LogY) = N3.frac (31001159250846640445769) (4092333964549820219857225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P02LogY ^ 2) = (q11EdgeS005G021082P02LogY * q11EdgeS005G021082P02LogY) := pow_two q11EdgeS005G021082P02LogY
  have hBridge8 : (q11EdgeS005G021082P02LogY ^ 2) = N3.frac (31001159250846640445769) (4092333964549820219857225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P02LogH0 = N3.frac (88602573684561763901939751840766817403049521904058671441953695135310006635216355122775462495975617988515119459832034400207868) (88378385934349816248594439114774700256961177882546931357694656642521173896470436695251413410958641364895003463179927470703125) := by simp only [q11EdgeS005G021082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P02LogH1 = N3.frac (21694777449894080460391190198267553115693580390024303850704991455233837394231726043359570340076803341) (64788250445785846094137684562968930878357771323966955721111400931850041622760139783587807122215234375) := by simp only [q11EdgeS005G021082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4092333964549820219857225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (64788250445785846094137684562968930878357771323966955721111400931850041622760139783587807122215234375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (88378385934349816248594439114774700256961177882546931357694656642521173896470436695251413410958641364895003463179927470703125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (31001159250846640445769 : Int) * (21694777449894080460391190198267553115693580390024303850704991455233837394231726043359570340076803341 : Int) * (88378385934349816248594439114774700256961177882546931357694656642521173896470436695251413410958641364895003463179927470703125 : Int) = (224187750211947653345312725992117146088344021511740084259038492788832738745918427524049085016976623620115996652106929504743 : Int) * 4092333964549820219857225 * 64788250445785846094137684562968930878357771323966955721111400931850041622760139783587807122215234375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P02LogY ^ 2) * q11EdgeS005G021082P02LogH1) = N3.frac (224187750211947653345312725992117146088344021511740084259038492788832738745918427524049085016976623620115996652106929504743) (88378385934349816248594439114774700256961177882546931357694656642521173896470436695251413410958641364895003463179927470703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (88378385934349816248594439114774700256961177882546931357694656642521173896470436695251413410958641364895003463179927470703125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (88378385934349816248594439114774700256961177882546931357694656642521173896470436695251413410958641364895003463179927470703125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 88378385934349816248594439114774700256961177882546931357694656642521173896470436695251413410958641364895003463179927470703125 + (224187750211947653345312725992117146088344021511740084259038492788832738745918427524049085016976623620115996652106929504743 : Int) * 1) * (88378385934349816248594439114774700256961177882546931357694656642521173896470436695251413410958641364895003463179927470703125 : Int) = (88602573684561763901939751840766817403049521904058671441953695135310006635216355122775462495975617988515119459832034400207868 : Int) * 1 * 88378385934349816248594439114774700256961177882546931357694656642521173896470436695251413410958641364895003463179927470703125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G021082P02LogY ^ 2) * q11EdgeS005G021082P02LogH1)) = N3.frac (88602573684561763901939751840766817403049521904058671441953695135310006635216355122775462495975617988515119459832034400207868) (88378385934349816248594439114774700256961177882546931357694656642521173896470436695251413410958641364895003463179927470703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88378385934349816248594439114774700256961177882546931357694656642521173896470436695251413410958641364895003463179927470703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (88378385934349816248594439114774700256961177882546931357694656642521173896470436695251413410958641364895003463179927470703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (88602573684561763901939751840766817403049521904058671441953695135310006635216355122775462495975617988515119459832034400207868 : Int) * 88378385934349816248594439114774700256961177882546931357694656642521173896470436695251413410958641364895003463179927470703125 = (88602573684561763901939751840766817403049521904058671441953695135310006635216355122775462495975617988515119459832034400207868 : Int) * 88378385934349816248594439114774700256961177882546931357694656642521173896470436695251413410958641364895003463179927470703125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G021082P02LogY ^ 2) * q11EdgeS005G021082P02LogH1)) = q11EdgeS005G021082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P02LogY ^ 2) 0 5 q11EdgeS005G021082P02LogH1 q11EdgeS005G021082P02LogH0 q11EdgeS005G021082P02LogH1_exact hBridge32
theorem q11EdgeS005G021082P02LogP0_exact : (q11EdgeS005G021082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G021082P02LogP0 := by
  have hBridge1 : q11EdgeS005G021082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G021082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G021082P02LogP1_exact : (q11EdgeS005G021082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G021082P02LogP1 := by
  have hBridge1 : q11EdgeS005G021082P02LogP1 = N3.frac (31001159250846640445769) (4092333964549820219857225) := by simp only [q11EdgeS005G021082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P02LogY = N3.frac (-176071460637) (2022951794915) := by simp only [q11EdgeS005G021082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2022951794915 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2022951794915 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4092333964549820219857225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-176071460637 : Int) * (-176071460637 : Int) * (4092333964549820219857225 : Int) = (31001159250846640445769 : Int) * 2022951794915 * 2022951794915 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P02LogY * q11EdgeS005G021082P02LogY) = N3.frac (31001159250846640445769) (4092333964549820219857225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P02LogY ^ 2) = (q11EdgeS005G021082P02LogY * q11EdgeS005G021082P02LogY) := pow_two q11EdgeS005G021082P02LogY
  have hBridge10 : (q11EdgeS005G021082P02LogY ^ 2) = N3.frac (31001159250846640445769) (4092333964549820219857225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4092333964549820219857225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4092333964549820219857225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (31001159250846640445769 : Int) * (4092333964549820219857225 : Int) = (31001159250846640445769 : Int) * 1 * 4092333964549820219857225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P02LogP0 * (q11EdgeS005G021082P02LogY ^ 2)) = N3.frac (31001159250846640445769) (4092333964549820219857225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4092333964549820219857225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4092333964549820219857225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (31001159250846640445769 : Int) * 4092333964549820219857225 = (31001159250846640445769 : Int) * 4092333964549820219857225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P02LogP0 * (q11EdgeS005G021082P02LogY ^ 2)) = q11EdgeS005G021082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P02LogY ^ 2) 0 q11EdgeS005G021082P02LogP0 q11EdgeS005G021082P02LogP1 q11EdgeS005G021082P02LogP0_exact hBridge19
theorem q11EdgeS005G021082P02LogP2_exact : (q11EdgeS005G021082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G021082P02LogP2 := by
  have hBridge1 : q11EdgeS005G021082P02LogP2 = N3.frac (961071874896354233074268315470911931030001361) (16747197277408049215933640470743647236199384700625) := by simp only [q11EdgeS005G021082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P02LogP1 = N3.frac (31001159250846640445769) (4092333964549820219857225) := by simp only [q11EdgeS005G021082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P02LogY = N3.frac (-176071460637) (2022951794915) := by simp only [q11EdgeS005G021082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2022951794915 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2022951794915 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4092333964549820219857225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-176071460637 : Int) * (-176071460637 : Int) * (4092333964549820219857225 : Int) = (31001159250846640445769 : Int) * 2022951794915 * 2022951794915 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P02LogY * q11EdgeS005G021082P02LogY) = N3.frac (31001159250846640445769) (4092333964549820219857225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P02LogY ^ 2) = (q11EdgeS005G021082P02LogY * q11EdgeS005G021082P02LogY) := pow_two q11EdgeS005G021082P02LogY
  have hBridge10 : (q11EdgeS005G021082P02LogY ^ 2) = N3.frac (31001159250846640445769) (4092333964549820219857225) := hBridge9.trans hBridge8
  have hInt11 : (4092333964549820219857225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4092333964549820219857225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16747197277408049215933640470743647236199384700625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31001159250846640445769 : Int) * (31001159250846640445769 : Int) * (16747197277408049215933640470743647236199384700625 : Int) = (961071874896354233074268315470911931030001361 : Int) * 4092333964549820219857225 * 4092333964549820219857225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P02LogP1 * (q11EdgeS005G021082P02LogY ^ 2)) = N3.frac (961071874896354233074268315470911931030001361) (16747197277408049215933640470743647236199384700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16747197277408049215933640470743647236199384700625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (16747197277408049215933640470743647236199384700625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (961071874896354233074268315470911931030001361 : Int) * 16747197277408049215933640470743647236199384700625 = (961071874896354233074268315470911931030001361 : Int) * 16747197277408049215933640470743647236199384700625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P02LogP1 * (q11EdgeS005G021082P02LogY ^ 2)) = q11EdgeS005G021082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P02LogY ^ 2) 1 q11EdgeS005G021082P02LogP1 q11EdgeS005G021082P02LogP2 q11EdgeS005G021082P02LogP1_exact hBridge19
theorem q11EdgeS005G021082P02LogP3_exact : (q11EdgeS005G021082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G021082P02LogP3 := by
  have hBridge1 : q11EdgeS005G021082P02LogP3 = N3.frac (29794342245171637144525307073705908166479894316517920185589716691609) (68535124229353237382405620426982703404153722455068772953313904486868265625) := by simp only [q11EdgeS005G021082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P02LogP2 = N3.frac (961071874896354233074268315470911931030001361) (16747197277408049215933640470743647236199384700625) := by simp only [q11EdgeS005G021082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P02LogY = N3.frac (-176071460637) (2022951794915) := by simp only [q11EdgeS005G021082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2022951794915 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2022951794915 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4092333964549820219857225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-176071460637 : Int) * (-176071460637 : Int) * (4092333964549820219857225 : Int) = (31001159250846640445769 : Int) * 2022951794915 * 2022951794915 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P02LogY * q11EdgeS005G021082P02LogY) = N3.frac (31001159250846640445769) (4092333964549820219857225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P02LogY ^ 2) = (q11EdgeS005G021082P02LogY * q11EdgeS005G021082P02LogY) := pow_two q11EdgeS005G021082P02LogY
  have hBridge10 : (q11EdgeS005G021082P02LogY ^ 2) = N3.frac (31001159250846640445769) (4092333964549820219857225) := hBridge9.trans hBridge8
  have hInt11 : (16747197277408049215933640470743647236199384700625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4092333964549820219857225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (68535124229353237382405620426982703404153722455068772953313904486868265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (961071874896354233074268315470911931030001361 : Int) * (31001159250846640445769 : Int) * (68535124229353237382405620426982703404153722455068772953313904486868265625 : Int) = (29794342245171637144525307073705908166479894316517920185589716691609 : Int) * 16747197277408049215933640470743647236199384700625 * 4092333964549820219857225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P02LogP2 * (q11EdgeS005G021082P02LogY ^ 2)) = N3.frac (29794342245171637144525307073705908166479894316517920185589716691609) (68535124229353237382405620426982703404153722455068772953313904486868265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (68535124229353237382405620426982703404153722455068772953313904486868265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (68535124229353237382405620426982703404153722455068772953313904486868265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (29794342245171637144525307073705908166479894316517920185589716691609 : Int) * 68535124229353237382405620426982703404153722455068772953313904486868265625 = (29794342245171637144525307073705908166479894316517920185589716691609 : Int) * 68535124229353237382405620426982703404153722455068772953313904486868265625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P02LogP2 * (q11EdgeS005G021082P02LogY ^ 2)) = q11EdgeS005G021082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P02LogY ^ 2) 2 q11EdgeS005G021082P02LogP2 q11EdgeS005G021082P02LogP3 q11EdgeS005G021082P02LogP2_exact hBridge19
theorem q11EdgeS005G021082P02LogP4_exact : (q11EdgeS005G021082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G021082P02LogP4 := by
  have hBridge1 : q11EdgeS005G021082P02LogP4 = N3.frac (923659148716793561900490573407064770993702694658419464339969103844758188683176263661852321) (280468616648423576165098201571294073066483858545311496628187882821861652046580691703843320875390625) := by simp only [q11EdgeS005G021082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P02LogP3 = N3.frac (29794342245171637144525307073705908166479894316517920185589716691609) (68535124229353237382405620426982703404153722455068772953313904486868265625) := by simp only [q11EdgeS005G021082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P02LogY = N3.frac (-176071460637) (2022951794915) := by simp only [q11EdgeS005G021082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2022951794915 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2022951794915 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4092333964549820219857225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-176071460637 : Int) * (-176071460637 : Int) * (4092333964549820219857225 : Int) = (31001159250846640445769 : Int) * 2022951794915 * 2022951794915 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P02LogY * q11EdgeS005G021082P02LogY) = N3.frac (31001159250846640445769) (4092333964549820219857225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P02LogY ^ 2) = (q11EdgeS005G021082P02LogY * q11EdgeS005G021082P02LogY) := pow_two q11EdgeS005G021082P02LogY
  have hBridge10 : (q11EdgeS005G021082P02LogY ^ 2) = N3.frac (31001159250846640445769) (4092333964549820219857225) := hBridge9.trans hBridge8
  have hInt11 : (68535124229353237382405620426982703404153722455068772953313904486868265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4092333964549820219857225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (280468616648423576165098201571294073066483858545311496628187882821861652046580691703843320875390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (29794342245171637144525307073705908166479894316517920185589716691609 : Int) * (31001159250846640445769 : Int) * (280468616648423576165098201571294073066483858545311496628187882821861652046580691703843320875390625 : Int) = (923659148716793561900490573407064770993702694658419464339969103844758188683176263661852321 : Int) * 68535124229353237382405620426982703404153722455068772953313904486868265625 * 4092333964549820219857225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P02LogP3 * (q11EdgeS005G021082P02LogY ^ 2)) = N3.frac (923659148716793561900490573407064770993702694658419464339969103844758188683176263661852321) (280468616648423576165098201571294073066483858545311496628187882821861652046580691703843320875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (280468616648423576165098201571294073066483858545311496628187882821861652046580691703843320875390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (280468616648423576165098201571294073066483858545311496628187882821861652046580691703843320875390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (923659148716793561900490573407064770993702694658419464339969103844758188683176263661852321 : Int) * 280468616648423576165098201571294073066483858545311496628187882821861652046580691703843320875390625 = (923659148716793561900490573407064770993702694658419464339969103844758188683176263661852321 : Int) * 280468616648423576165098201571294073066483858545311496628187882821861652046580691703843320875390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P02LogP3 * (q11EdgeS005G021082P02LogY ^ 2)) = q11EdgeS005G021082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P02LogY ^ 2) 3 q11EdgeS005G021082P02LogP3 q11EdgeS005G021082P02LogP4 q11EdgeS005G021082P02LogP3_exact hBridge19
theorem q11EdgeS005G021082P02LogP5_exact : (q11EdgeS005G021082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G021082P02LogP5 := by
  have hBridge1 : q11EdgeS005G021082P02LogP5 = N3.frac (28634504362870757555260042084900010674529697719067750517800539078848913526551508670241809316280589775331687279849) (1147771245900646964267460248243827276064430881591518589060969566785989271382732944094174200142320017725909135885453603515625) := by simp only [q11EdgeS005G021082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P02LogP4 = N3.frac (923659148716793561900490573407064770993702694658419464339969103844758188683176263661852321) (280468616648423576165098201571294073066483858545311496628187882821861652046580691703843320875390625) := by simp only [q11EdgeS005G021082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P02LogY = N3.frac (-176071460637) (2022951794915) := by simp only [q11EdgeS005G021082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2022951794915 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2022951794915 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4092333964549820219857225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-176071460637 : Int) * (-176071460637 : Int) * (4092333964549820219857225 : Int) = (31001159250846640445769 : Int) * 2022951794915 * 2022951794915 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P02LogY * q11EdgeS005G021082P02LogY) = N3.frac (31001159250846640445769) (4092333964549820219857225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P02LogY ^ 2) = (q11EdgeS005G021082P02LogY * q11EdgeS005G021082P02LogY) := pow_two q11EdgeS005G021082P02LogY
  have hBridge10 : (q11EdgeS005G021082P02LogY ^ 2) = N3.frac (31001159250846640445769) (4092333964549820219857225) := hBridge9.trans hBridge8
  have hInt11 : (280468616648423576165098201571294073066483858545311496628187882821861652046580691703843320875390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4092333964549820219857225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1147771245900646964267460248243827276064430881591518589060969566785989271382732944094174200142320017725909135885453603515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (923659148716793561900490573407064770993702694658419464339969103844758188683176263661852321 : Int) * (31001159250846640445769 : Int) * (1147771245900646964267460248243827276064430881591518589060969566785989271382732944094174200142320017725909135885453603515625 : Int) = (28634504362870757555260042084900010674529697719067750517800539078848913526551508670241809316280589775331687279849 : Int) * 280468616648423576165098201571294073066483858545311496628187882821861652046580691703843320875390625 * 4092333964549820219857225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P02LogP4 * (q11EdgeS005G021082P02LogY ^ 2)) = N3.frac (28634504362870757555260042084900010674529697719067750517800539078848913526551508670241809316280589775331687279849) (1147771245900646964267460248243827276064430881591518589060969566785989271382732944094174200142320017725909135885453603515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1147771245900646964267460248243827276064430881591518589060969566785989271382732944094174200142320017725909135885453603515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1147771245900646964267460248243827276064430881591518589060969566785989271382732944094174200142320017725909135885453603515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (28634504362870757555260042084900010674529697719067750517800539078848913526551508670241809316280589775331687279849 : Int) * 1147771245900646964267460248243827276064430881591518589060969566785989271382732944094174200142320017725909135885453603515625 = (28634504362870757555260042084900010674529697719067750517800539078848913526551508670241809316280589775331687279849 : Int) * 1147771245900646964267460248243827276064430881591518589060969566785989271382732944094174200142320017725909135885453603515625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P02LogP4 * (q11EdgeS005G021082P02LogY ^ 2)) = q11EdgeS005G021082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P02LogY ^ 2) 4 q11EdgeS005G021082P02LogP4 q11EdgeS005G021082P02LogP5 q11EdgeS005G021082P02LogP4_exact hBridge19
theorem q11EdgeS005G021082P02LogP6_exact : (q11EdgeS005G021082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G021082P02LogP6 := by
  have hBridge1 : q11EdgeS005G021082P02LogP6 = N3.frac (887702829822419271676912513344807337929268523024457776992904814548746203901247572401442969740061175173536254570267208231692264411008881) (4697063253132881180212116726310487977395463838692167578502908206581033028689568654469726607076386705644348701593076515474915310396208072695556640625) := by simp only [q11EdgeS005G021082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P02LogP5 = N3.frac (28634504362870757555260042084900010674529697719067750517800539078848913526551508670241809316280589775331687279849) (1147771245900646964267460248243827276064430881591518589060969566785989271382732944094174200142320017725909135885453603515625) := by simp only [q11EdgeS005G021082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P02LogY = N3.frac (-176071460637) (2022951794915) := by simp only [q11EdgeS005G021082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2022951794915 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2022951794915 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4092333964549820219857225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-176071460637 : Int) * (-176071460637 : Int) * (4092333964549820219857225 : Int) = (31001159250846640445769 : Int) * 2022951794915 * 2022951794915 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P02LogY * q11EdgeS005G021082P02LogY) = N3.frac (31001159250846640445769) (4092333964549820219857225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P02LogY ^ 2) = (q11EdgeS005G021082P02LogY * q11EdgeS005G021082P02LogY) := pow_two q11EdgeS005G021082P02LogY
  have hBridge10 : (q11EdgeS005G021082P02LogY ^ 2) = N3.frac (31001159250846640445769) (4092333964549820219857225) := hBridge9.trans hBridge8
  have hInt11 : (1147771245900646964267460248243827276064430881591518589060969566785989271382732944094174200142320017725909135885453603515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4092333964549820219857225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4697063253132881180212116726310487977395463838692167578502908206581033028689568654469726607076386705644348701593076515474915310396208072695556640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (28634504362870757555260042084900010674529697719067750517800539078848913526551508670241809316280589775331687279849 : Int) * (31001159250846640445769 : Int) * (4697063253132881180212116726310487977395463838692167578502908206581033028689568654469726607076386705644348701593076515474915310396208072695556640625 : Int) = (887702829822419271676912513344807337929268523024457776992904814548746203901247572401442969740061175173536254570267208231692264411008881 : Int) * 1147771245900646964267460248243827276064430881591518589060969566785989271382732944094174200142320017725909135885453603515625 * 4092333964549820219857225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P02LogP5 * (q11EdgeS005G021082P02LogY ^ 2)) = N3.frac (887702829822419271676912513344807337929268523024457776992904814548746203901247572401442969740061175173536254570267208231692264411008881) (4697063253132881180212116726310487977395463838692167578502908206581033028689568654469726607076386705644348701593076515474915310396208072695556640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4697063253132881180212116726310487977395463838692167578502908206581033028689568654469726607076386705644348701593076515474915310396208072695556640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4697063253132881180212116726310487977395463838692167578502908206581033028689568654469726607076386705644348701593076515474915310396208072695556640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (887702829822419271676912513344807337929268523024457776992904814548746203901247572401442969740061175173536254570267208231692264411008881 : Int) * 4697063253132881180212116726310487977395463838692167578502908206581033028689568654469726607076386705644348701593076515474915310396208072695556640625 = (887702829822419271676912513344807337929268523024457776992904814548746203901247572401442969740061175173536254570267208231692264411008881 : Int) * 4697063253132881180212116726310487977395463838692167578502908206581033028689568654469726607076386705644348701593076515474915310396208072695556640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P02LogP5 * (q11EdgeS005G021082P02LogY ^ 2)) = q11EdgeS005G021082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P02LogY ^ 2) 5 q11EdgeS005G021082P02LogP5 q11EdgeS005G021082P02LogP6 q11EdgeS005G021082P02LogP5_exact hBridge19
def q11EdgeS005G021082P02LogPositive : QI := ⟨((-191881686401 : Rat) / 1099511627776), ((-191881686399 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G021082P02LogPositive_exact : logPos q11EdgeS005G021082P02LogArgument q11EdgeS005G021082P02LogK = q11EdgeS005G021082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G021082P02LogArgument q11EdgeS005G021082P02LogK q11EdgeS005G021082P02LogDown q11EdgeS005G021082P02LogUp q11EdgeS005G021082P02LogY q11EdgeS005G021082P02LogH0 q11EdgeS005G021082P02LogP6 q11EdgeS005G021082P02LogPositive
    q11EdgeS005G021082P02LogDown_exact q11EdgeS005G021082P02LogUp_exact q11EdgeS005G021082P02LogY_exact q11EdgeS005G021082P02LogH0_exact q11EdgeS005G021082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P02LogDown = N3.frac (923440167139) (1099511627776) := by simp only [q11EdgeS005G021082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G021082P02LogUp = N3.frac (230860041785) (274877906944) := by simp only [q11EdgeS005G021082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G021082P02LogY = N3.frac (-176071460637) (2022951794915) := by simp only [q11EdgeS005G021082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G021082P02LogH0 = N3.frac (88602573684561763901939751840766817403049521904058671441953695135310006635216355122775462495975617988515119459832034400207868) (88378385934349816248594439114774700256961177882546931357694656642521173896470436695251413410958641364895003463179927470703125) := by simp only [q11EdgeS005G021082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G021082P02LogP6 = N3.frac (887702829822419271676912513344807337929268523024457776992904814548746203901247572401442969740061175173536254570267208231692264411008881) (4697063253132881180212116726310487977395463838692167578502908206581033028689568654469726607076386705644348701593076515474915310396208072695556640625) := by simp only [q11EdgeS005G021082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (923440167139 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G021082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2022951794915 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-176071460637 : Int) * 1 < (0 : Int) * 2022951794915 := by decide +kernel
  have hBridge16 : q11EdgeS005G021082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G021082P02LogY) = N3.frac (176071460637) (2022951794915) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-176071460637) (2022951794915))
  have hInt18 : (2022951794915 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (88378385934349816248594439114774700256961177882546931357694656642521173896470436695251413410958641364895003463179927470703125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (178785214457583550133594552453121163580650726520970913841773703551492836244757714295892727616889486079944112726354975390458402795849609375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-176071460637 : Int) * (88602573684561763901939751840766817403049521904058671441953695135310006635216355122775462495975617988515119459832034400207868 : Int) * (178785214457583550133594552453121163580650726520970913841773703551492836244757714295892727616889486079944112726354975390458402795849609375 : Int) = (-15600384564838208667455672544177122982276800459692135659330466063393434222064705288978373147049640793576588974051168747527829535179691916 : Int) * 2022951794915 * 88378385934349816248594439114774700256961177882546931357694656642521173896470436695251413410958641364895003463179927470703125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082P02LogY * q11EdgeS005G021082P02LogH0) = N3.frac (-15600384564838208667455672544177122982276800459692135659330466063393434222064705288978373147049640793576588974051168747527829535179691916) (178785214457583550133594552453121163580650726520970913841773703551492836244757714295892727616889486079944112726354975390458402795849609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (178785214457583550133594552453121163580650726520970913841773703551492836244757714295892727616889486079944112726354975390458402795849609375 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (178785214457583550133594552453121163580650726520970913841773703551492836244757714295892727616889486079944112726354975390458402795849609375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-15600384564838208667455672544177122982276800459692135659330466063393434222064705288978373147049640793576588974051168747527829535179691916 : Int) * (178785214457583550133594552453121163580650726520970913841773703551492836244757714295892727616889486079944112726354975390458402795849609375 : Int) = (-31200769129676417334911345088354245964553600919384271318660932126786868444129410577956746294099281587153177948102337495055659070359383832 : Int) * 1 * 178785214457583550133594552453121163580650726520970913841773703551492836244757714295892727616889486079944112726354975390458402795849609375 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G021082P02LogY * q11EdgeS005G021082P02LogH0)) = N3.frac (-31200769129676417334911345088354245964553600919384271318660932126786868444129410577956746294099281587153177948102337495055659070359383832) (178785214457583550133594552453121163580650726520970913841773703551492836244757714295892727616889486079944112726354975390458402795849609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2022951794915 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4697063253132881180212116726310487977395463838692167578502908206581033028689568654469726607076386705644348701593076515474915310396208072695556640625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9501932538754450980515525111921295459461681519261296429084427325050584380782461599896654877314509426695878967513863856916913700823623480469289108497391357421875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (176071460637 : Int) * (887702829822419271676912513344807337929268523024457776992904814548746203901247572401442969740061175173536254570267208231692264411008881 : Int) * (9501932538754450980515525111921295459461681519261296429084427325050584380782461599896654877314509426695878967513863856916913700823623480469289108497391357421875 : Int) = (156299133858431604493171710575082982408561959841903945670074764283107352157901687779272473408587563326539250290661214104738286909140346180448917197 : Int) * 2022951794915 * 4697063253132881180212116726310487977395463838692167578502908206581033028689568654469726607076386705644348701593076515474915310396208072695556640625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G021082P02LogY) * q11EdgeS005G021082P02LogP6) = N3.frac (156299133858431604493171710575082982408561959841903945670074764283107352157901687779272473408587563326539250290661214104738286909140346180448917197) (9501932538754450980515525111921295459461681519261296429084427325050584380782461599896654877314509426695878967513863856916913700823623480469289108497391357421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2022951794915 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2022951794915 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4092333964549820219857225 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-176071460637 : Int) * (-176071460637 : Int) * (4092333964549820219857225 : Int) = (31001159250846640445769 : Int) * 2022951794915 * 2022951794915 := by decide +kernel
  have hBridge37 : (q11EdgeS005G021082P02LogY * q11EdgeS005G021082P02LogY) = N3.frac (31001159250846640445769) (4092333964549820219857225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G021082P02LogY ^ 2) = (q11EdgeS005G021082P02LogY * q11EdgeS005G021082P02LogY) := pow_two q11EdgeS005G021082P02LogY
  have hBridge39 : (q11EdgeS005G021082P02LogY ^ 2) = N3.frac (31001159250846640445769) (4092333964549820219857225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4092333964549820219857225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4092333964549820219857225 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4092333964549820219857225 - (31001159250846640445769 : Int) * 1) * (4092333964549820219857225 : Int) = (4061332805298973579411456 : Int) * 1 * 4092333964549820219857225 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G021082P02LogY ^ 2)) = N3.frac (4061332805298973579411456) (4092333964549820219857225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (9501932538754450980515525111921295459461681519261296429084427325050584380782461599896654877314509426695878967513863856916913700823623480469289108497391357421875 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4092333964549820219857225 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (9429951384142810502573483575610134999681158481002671651631029085943002529193288043638516645353614100585614366458310409279528243189157406362055370342400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4061332805298973579411456 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (156299133858431604493171710575082982408561959841903945670074764283107352157901687779272473408587563326539250290661214104738286909140346180448917197 : Int) * 4092333964549820219857225 * (9429951384142810502573483575610134999681158481002671651631029085943002529193288043638516645353614100585614366458310409279528243189157406362055370342400000000000 : Int) = (156299133858431604493171710575082982408561959841903945670074764283107352157901687779272473408587563326539250290661214104738286909140346180448917197 : Int) * 9501932538754450980515525111921295459461681519261296429084427325050584380782461599896654877314509426695878967513863856916913700823623480469289108497391357421875 * (4061332805298973579411456 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G021082P02LogY) * q11EdgeS005G021082P02LogP6) / ((1 : Rat) - (q11EdgeS005G021082P02LogY ^ 2))) = N3.frac (156299133858431604493171710575082982408561959841903945670074764283107352157901687779272473408587563326539250290661214104738286909140346180448917197) (9429951384142810502573483575610134999681158481002671651631029085943002529193288043638516645353614100585614366458310409279528243189157406362055370342400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (9429951384142810502573483575610134999681158481002671651631029085943002529193288043638516645353614100585614366458310409279528243189157406362055370342400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (4714975692071405251286741787805067499840579240501335825815514542971501264596644021819258322676807050292807183229155204639764121594578703181027685171200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (156299133858431604493171710575082982408561959841903945670074764283107352157901687779272473408587563326539250290661214104738286909140346180448917197 : Int) * (4714975692071405251286741787805067499840579240501335825815514542971501264596644021819258322676807050292807183229155204639764121594578703181027685171200000000000 : Int) = (156299133858431604493171710575082982408561959841903945670074764283107352157901687779272473408587563326539250290661214104738286909140346180448917197 : Int) * 1 * 9429951384142810502573483575610134999681158481002671651631029085943002529193288043638516645353614100585614366458310409279528243189157406362055370342400000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G021082P02LogY) * q11EdgeS005G021082P02LogP6) / ((1 : Rat) - (q11EdgeS005G021082P02LogY ^ 2)))) = N3.frac (156299133858431604493171710575082982408561959841903945670074764283107352157901687779272473408587563326539250290661214104738286909140346180448917197) (4714975692071405251286741787805067499840579240501335825815514542971501264596644021819258322676807050292807183229155204639764121594578703181027685171200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G021082P02LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G021082P02LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G021082P02LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G021082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((230860041785 : Int) * 1099511627776 - (923440167139 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G021082P02LogUp - q11EdgeS005G021082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (923440167139 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (923440167139 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (923440167139 : Int) = (1 : Int) * 1099511627776 * (923440167139 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G021082P02LogUp - q11EdgeS005G021082P02LogDown) / q11EdgeS005G021082P02LogDown) = N3.frac (1) (923440167139) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (178785214457583550133594552453121163580650726520970913841773703551492836244757714295892727616889486079944112726354975390458402795849609375 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (4714975692071405251286741787805067499840579240501335825815514542971501264596644021819258322676807050292807183229155204639764121594578703181027685171200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (10372946522557091552830831933171148499649274329102938816794131994537302782112616848002368309888975510644175803104141450207481067508073146998260907376640000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-31200769129676417334911345088354245964553600919384271318660932126786868444129410577956746294099281587153177948102337495055659070359383832 : Int) * 4714975692071405251286741787805067499840579240501335825815514542971501264596644021819258322676807050292807183229155204639764121594578703181027685171200000000000 - (156299133858431604493171710575082982408561959841903945670074764283107352157901687779272473408587563326539250290661214104738286909140346180448917197 : Int) * 178785214457583550133594552453121163580650726520970913841773703551492836244757714295892727616889486079944112726354975390458402795849609375) * (10372946522557091552830831933171148499649274329102938816794131994537302782112616848002368309888975510644175803104141450207481067508073146998260907376640000000000 : Int) = (-1810238674527691549297859047237669964286165598780102884015875400262348609631059824227211565962935655760688720657254254964108077075651128078671363317905064217539 : Int) * 178785214457583550133594552453121163580650726520970913841773703551492836244757714295892727616889486079944112726354975390458402795849609375 * 4714975692071405251286741787805067499840579240501335825815514542971501264596644021819258322676807050292807183229155204639764121594578703181027685171200000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G021082P02LogY * q11EdgeS005G021082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082P02LogY) * q11EdgeS005G021082P02LogP6) / ((1 : Rat) - (q11EdgeS005G021082P02LogY ^ 2))))) = N3.frac (-1810238674527691549297859047237669964286165598780102884015875400262348609631059824227211565962935655760688720657254254964108077075651128078671363317905064217539) (10372946522557091552830831933171148499649274329102938816794131994537302782112616848002368309888975510644175803104141450207481067508073146998260907376640000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G021082P02LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (10372946522557091552830831933171148499649274329102938816794131994537302782112616848002368309888975510644175803104141450207481067508073146998260907376640000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (10372946522557091552830831933171148499649274329102938816794131994537302782112616848002368309888975510644175803104141450207481067508073146998260907376640000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-1810238674527691549297859047237669964286165598780102884015875400262348609631059824227211565962935655760688720657254254964108077075651128078671363317905064217539 : Int) * 1 + (0 : Int) * 10372946522557091552830831933171148499649274329102938816794131994537302782112616848002368309888975510644175803104141450207481067508073146998260907376640000000000) * (10372946522557091552830831933171148499649274329102938816794131994537302782112616848002368309888975510644175803104141450207481067508073146998260907376640000000000 : Int) = (-1810238674527691549297859047237669964286165598780102884015875400262348609631059824227211565962935655760688720657254254964108077075651128078671363317905064217539 : Int) * 10372946522557091552830831933171148499649274329102938816794131994537302782112616848002368309888975510644175803104141450207481067508073146998260907376640000000000 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G021082P02LogY * q11EdgeS005G021082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082P02LogY) * q11EdgeS005G021082P02LogP6) / ((1 : Rat) - (q11EdgeS005G021082P02LogY ^ 2))))) + ((q11EdgeS005G021082P02LogK : Rat) * L2.lo)) = N3.frac (-1810238674527691549297859047237669964286165598780102884015875400262348609631059824227211565962935655760688720657254254964108077075651128078671363317905064217539) (10372946522557091552830831933171148499649274329102938816794131994537302782112616848002368309888975510644175803104141450207481067508073146998260907376640000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (178785214457583550133594552453121163580650726520970913841773703551492836244757714295892727616889486079944112726354975390458402795849609375 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4714975692071405251286741787805067499840579240501335825815514542971501264596644021819258322676807050292807183229155204639764121594578703181027685171200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (51864732612785457764154159665855742498246371645514694083970659972686513910563084240011841549444877553220879015520707251037405337540365734991304536883200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-31200769129676417334911345088354245964553600919384271318660932126786868444129410577956746294099281587153177948102337495055659070359383832 : Int) * 4714975692071405251286741787805067499840579240501335825815514542971501264596644021819258322676807050292807183229155204639764121594578703181027685171200000000000 + (156299133858431604493171710575082982408561959841903945670074764283107352157901687779272473408587563326539250290661214104738286909140346180448917197 : Int) * 178785214457583550133594552453121163580650726520970913841773703551492836244757714295892727616889486079944112726354975390458402795849609375) * (51864732612785457764154159665855742498246371645514694083970659972686513910563084240011841549444877553220879015520707251037405337540365734991304536883200000000000 : Int) = (-9051193372635019165544409740889500043798176168287526056962855114507001403341070759388583992683534284388454676893087411314145838667951398081355728973555444909361 : Int) * 178785214457583550133594552453121163580650726520970913841773703551492836244757714295892727616889486079944112726354975390458402795849609375 * 4714975692071405251286741787805067499840579240501335825815514542971501264596644021819258322676807050292807183229155204639764121594578703181027685171200000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G021082P02LogY * q11EdgeS005G021082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082P02LogY) * q11EdgeS005G021082P02LogP6) / ((1 : Rat) - (q11EdgeS005G021082P02LogY ^ 2))))) = N3.frac (-9051193372635019165544409740889500043798176168287526056962855114507001403341070759388583992683534284388454676893087411314145838667951398081355728973555444909361) (51864732612785457764154159665855742498246371645514694083970659972686513910563084240011841549444877553220879015520707251037405337540365734991304536883200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (51864732612785457764154159665855742498246371645514694083970659972686513910563084240011841549444877553220879015520707251037405337540365734991304536883200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (923440167139 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (51864732612785457764154159665855742498246371645514694083970659972686513910563084240011841549444877553220879015520707251037405337540365734991304536883200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-9051193372635019165544409740889500043798176168287526056962855114507001403341070759388583992683534284388454676893087411314145838667951398081355728973555444909361 : Int) * 923440167139 + (1 : Int) * 51864732612785457764154159665855742498246371645514694083970659972686513910563084240011841549444877553220879015520707251037405337540365734991304536883200000000000) * (51864732612785457764154159665855742498246371645514694083970659972686513910563084240011841549444877553220879015520707251037405337540365734991304536883200000000000 : Int) = (-9051193372578854473495684329999525915618251178430292785827315187970396016341375342070219259657188524773275605993184712842470811168877301042246679424755444909361 : Int) * 51864732612785457764154159665855742498246371645514694083970659972686513910563084240011841549444877553220879015520707251037405337540365734991304536883200000000000 * 923440167139 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G021082P02LogY * q11EdgeS005G021082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082P02LogY) * q11EdgeS005G021082P02LogP6) / ((1 : Rat) - (q11EdgeS005G021082P02LogY ^ 2))))) + ((q11EdgeS005G021082P02LogUp - q11EdgeS005G021082P02LogDown) / q11EdgeS005G021082P02LogDown)) = N3.frac (-9051193372578854473495684329999525915618251178430292785827315187970396016341375342070219259657188524773275605993184712842470811168877301042246679424755444909361) (51864732612785457764154159665855742498246371645514694083970659972686513910563084240011841549444877553220879015520707251037405337540365734991304536883200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G021082P02LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (51864732612785457764154159665855742498246371645514694083970659972686513910563084240011841549444877553220879015520707251037405337540365734991304536883200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (51864732612785457764154159665855742498246371645514694083970659972686513910563084240011841549444877553220879015520707251037405337540365734991304536883200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-9051193372578854473495684329999525915618251178430292785827315187970396016341375342070219259657188524773275605993184712842470811168877301042246679424755444909361 : Int) * 1 + (0 : Int) * 51864732612785457764154159665855742498246371645514694083970659972686513910563084240011841549444877553220879015520707251037405337540365734991304536883200000000000) * (51864732612785457764154159665855742498246371645514694083970659972686513910563084240011841549444877553220879015520707251037405337540365734991304536883200000000000 : Int) = (-9051193372578854473495684329999525915618251178430292785827315187970396016341375342070219259657188524773275605993184712842470811168877301042246679424755444909361 : Int) * 51864732612785457764154159665855742498246371645514694083970659972686513910563084240011841549444877553220879015520707251037405337540365734991304536883200000000000 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G021082P02LogY * q11EdgeS005G021082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082P02LogY) * q11EdgeS005G021082P02LogP6) / ((1 : Rat) - (q11EdgeS005G021082P02LogY ^ 2))))) + ((q11EdgeS005G021082P02LogUp - q11EdgeS005G021082P02LogDown) / q11EdgeS005G021082P02LogDown)) + ((q11EdgeS005G021082P02LogK : Rat) * L2.hi)) = N3.frac (-9051193372578854473495684329999525915618251178430292785827315187970396016341375342070219259657188524773275605993184712842470811168877301042246679424755444909361) (51864732612785457764154159665855742498246371645514694083970659972686513910563084240011841549444877553220879015520707251037405337540365734991304536883200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10372946522557091552830831933171148499649274329102938816794131994537302782112616848002368309888975510644175803104141450207481067508073146998260907376640000000000 : Nat) := by decide +kernel
  have hInt114 : (-191881686401 : Int) * 10372946522557091552830831933171148499649274329102938816794131994537302782112616848002368309888975510644175803104141450207481067508073146998260907376640000000000 ≤ (-1810238674527691549297859047237669964286165598780102884015875400262348609631059824227211565962935655760688720657254254964108077075651128078671363317905064217539 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-1810238674527691549297859047237669964286165598780102884015875400262348609631059824227211565962935655760688720657254254964108077075651128078671363317905064217539 : Int) * 1099511627776 < ((-191881686401 : Int)+1) * 10372946522557091552830831933171148499649274329102938816794131994537302782112616848002368309888975510644175803104141450207481067508073146998260907376640000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G021082P02LogY * q11EdgeS005G021082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082P02LogY) * q11EdgeS005G021082P02LogP6) / ((1 : Rat) - (q11EdgeS005G021082P02LogY ^ 2))))) + ((q11EdgeS005G021082P02LogK : Rat) * L2.lo))) = N3.frac (-191881686401) 1099511627776 := root129_rdn_cert (-191881686401 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (51864732612785457764154159665855742498246371645514694083970659972686513910563084240011841549444877553220879015520707251037405337540365734991304536883200000000000 : Nat) := by decide +kernel
  have hInt118 : ((-191881686399 : Int)-1) * 51864732612785457764154159665855742498246371645514694083970659972686513910563084240011841549444877553220879015520707251037405337540365734991304536883200000000000 < (-9051193372578854473495684329999525915618251178430292785827315187970396016341375342070219259657188524773275605993184712842470811168877301042246679424755444909361 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-9051193372578854473495684329999525915618251178430292785827315187970396016341375342070219259657188524773275605993184712842470811168877301042246679424755444909361 : Int) * 1099511627776 ≤ (-191881686399 : Int) * 51864732612785457764154159665855742498246371645514694083970659972686513910563084240011841549444877553220879015520707251037405337540365734991304536883200000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G021082P02LogY * q11EdgeS005G021082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082P02LogY) * q11EdgeS005G021082P02LogP6) / ((1 : Rat) - (q11EdgeS005G021082P02LogY ^ 2))))) + ((q11EdgeS005G021082P02LogUp - q11EdgeS005G021082P02LogDown) / q11EdgeS005G021082P02LogDown)) + ((q11EdgeS005G021082P02LogK : Rat) * L2.hi))) = N3.frac (-191881686399) 1099511627776 := root129_rup_cert (-191881686399 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G021082P02LogPositive.lo = N3.frac (-191881686401) (1099511627776) := by simp only [q11EdgeS005G021082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G021082P02LogPositive.hi = N3.frac (-191881686399) (1099511627776) := by simp only [q11EdgeS005G021082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-191881686401 : Int) * 1099511627776 = (-191881686401 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G021082P02LogY * q11EdgeS005G021082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082P02LogY) * q11EdgeS005G021082P02LogP6) / ((1 : Rat) - (q11EdgeS005G021082P02LogY ^ 2))))) + ((q11EdgeS005G021082P02LogK : Rat) * L2.lo))) = q11EdgeS005G021082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-191881686399 : Int) * 1099511627776 = (-191881686399 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G021082P02LogY * q11EdgeS005G021082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082P02LogY) * q11EdgeS005G021082P02LogP6) / ((1 : Rat) - (q11EdgeS005G021082P02LogY ^ 2))))) + ((q11EdgeS005G021082P02LogUp - q11EdgeS005G021082P02LogDown) / q11EdgeS005G021082P02LogDown)) + ((q11EdgeS005G021082P02LogK : Rat) * L2.hi))) = q11EdgeS005G021082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G021082P02LogValue : QI := ⟨((-191881686401 : Rat) / 1099511627776), ((-191881686399 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G021082P02LogValue_exact : logI q11EdgeS005G021082P02LogArgument = q11EdgeS005G021082P02LogValue := by
  refine q11LogI082_exact q11EdgeS005G021082P02LogArgument q11EdgeS005G021082P02LogK q11EdgeS005G021082P02LogPositive q11EdgeS005G021082P02LogValue q11EdgeS005G021082P02LogK_exact q11EdgeS005G021082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P02LogArgument = N3.frac (567296518937098001595155515529555244992588921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (675462408030653980970098047889188498025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 675462408030653980970098047889188498025000000 < (567296518937098001595155515529555244992588921 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G021082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082P02LogPositive.lo = N3.frac (-191881686401) (1099511627776) := by simp only [q11EdgeS005G021082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G021082P02LogPositive.hi = N3.frac (-191881686399) (1099511627776) := by simp only [q11EdgeS005G021082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G021082P02LogValue.lo = N3.frac (-191881686401) (1099511627776) := by simp only [q11EdgeS005G021082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G021082P02LogValue.hi = N3.frac (-191881686399) (1099511627776) := by simp only [q11EdgeS005G021082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-191881686401 : Int) * 1099511627776 = (-191881686401 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G021082P02LogPositive.lo = q11EdgeS005G021082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-191881686399 : Int) * 1099511627776 = (-191881686399 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G021082P02LogPositive.hi = q11EdgeS005G021082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G021082P02AtanMagnitude : Rat := ((4115476695771592483339 : Rat) / 23459739352850000000000)
def q11EdgeS005G021082P02AtanReduced : Rat := ((4115476695771592483339 : Rat) / 23459739352850000000000)
def q11EdgeS005G021082P02AtanRatio : Rat := ((-6997832569763630066644 : Rat) / 97954434107171592483339)
def q11EdgeS005G021082P02AtanDown : Rat := ((-78548749221 : Rat) / 1099511627776)
def q11EdgeS005G021082P02AtanUp : Rat := ((-19637187305 : Rat) / 274877906944)
def q11EdgeS005G021082P02AtanIndex : Nat := 1
theorem q11EdgeS005G021082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G021082P02AtanArgument = q11EdgeS005G021082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G021082P02AtanArgument = N3.frac (-4115476695771592483339) (23459739352850000000000) := by simp only [q11EdgeS005G021082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-4115476695771592483339 : Int) * 1 < (0 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G021082P02AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G021082P02AtanArgument) = N3.frac (4115476695771592483339) (23459739352850000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-4115476695771592483339) (23459739352850000000000))
  have hBridge8 : q11EdgeS005G021082P02AtanMagnitude = N3.frac (4115476695771592483339) (23459739352850000000000) := by simp only [q11EdgeS005G021082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4115476695771592483339 : Int) * 23459739352850000000000 = (4115476695771592483339 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G021082P02AtanArgument) = q11EdgeS005G021082P02AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G021082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G021082P02AtanMagnitude = q11EdgeS005G021082P02AtanReduced := by
  have hBridge1 : q11EdgeS005G021082P02AtanMagnitude = N3.frac (4115476695771592483339) (23459739352850000000000) := by simp only [q11EdgeS005G021082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (4115476695771592483339 : Int) * 1 ≤ (1 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G021082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G021082P02AtanReduced = N3.frac (4115476695771592483339) (23459739352850000000000) := by simp only [q11EdgeS005G021082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4115476695771592483339 : Int) * 23459739352850000000000 = (4115476695771592483339 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G021082P02AtanMagnitude = q11EdgeS005G021082P02AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G021082P02AtanIndex_exact : atIdx q11EdgeS005G021082P02AtanReduced = q11EdgeS005G021082P02AtanIndex := by
  have hBridge1 : q11EdgeS005G021082P02AtanReduced = N3.frac (4115476695771592483339) (23459739352850000000000) := by simp only [q11EdgeS005G021082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 23459739352850000000000 ≤ (4115476695771592483339 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G021082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (4115476695771592483339 : Int) * 8 < (3 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G021082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G021082P02AtanIndex]
theorem q11EdgeS005G021082P02AtanRatio_exact : (q11EdgeS005G021082P02AtanReduced - (q11EdgeS005G021082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G021082P02AtanReduced * ((q11EdgeS005G021082P02AtanIndex : Rat) / 4)) = q11EdgeS005G021082P02AtanRatio := by
  have hBridge1 : q11EdgeS005G021082P02AtanReduced = N3.frac (4115476695771592483339) (23459739352850000000000) := by simp only [q11EdgeS005G021082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G021082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G021082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G021082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G021082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((4115476695771592483339 : Int) * 4 - (1 : Int) * 23459739352850000000000) * (23459739352850000000000 : Int) = (-1749458142440907516661 : Int) * 23459739352850000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G021082P02AtanReduced - ((q11EdgeS005G021082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1749458142440907516661) (23459739352850000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (93838957411400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4115476695771592483339 : Int) * (1 : Int) * (93838957411400000000000 : Int) = (4115476695771592483339 : Int) * 23459739352850000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082P02AtanReduced * ((q11EdgeS005G021082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (4115476695771592483339) (93838957411400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (93838957411400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (93838957411400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 93838957411400000000000 + (4115476695771592483339 : Int) * 1) * (93838957411400000000000 : Int) = (97954434107171592483339 : Int) * 1 * 93838957411400000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G021082P02AtanReduced * ((q11EdgeS005G021082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (97954434107171592483339) (93838957411400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (93838957411400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (97954434107171592483339 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (97954434107171592483339 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-1749458142440907516661 : Int) * 93838957411400000000000 * (97954434107171592483339 : Int) = (-6997832569763630066644 : Int) * 23459739352850000000000 * (97954434107171592483339 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G021082P02AtanReduced - ((q11EdgeS005G021082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G021082P02AtanReduced * ((q11EdgeS005G021082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-6997832569763630066644) (97954434107171592483339) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G021082P02AtanRatio = N3.frac (-6997832569763630066644) (97954434107171592483339) := by simp only [q11EdgeS005G021082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (97954434107171592483339 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (97954434107171592483339 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-6997832569763630066644 : Int) * 97954434107171592483339 = (-6997832569763630066644 : Int) * 97954434107171592483339 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G021082P02AtanReduced - ((q11EdgeS005G021082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G021082P02AtanReduced * ((q11EdgeS005G021082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G021082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G021082P02AtanDown_exact : rdn q11EdgeS005G021082P02AtanRatio = q11EdgeS005G021082P02AtanDown := by
  have hBridge1 : q11EdgeS005G021082P02AtanRatio = N3.frac (-6997832569763630066644) (97954434107171592483339) := by simp only [q11EdgeS005G021082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (97954434107171592483339 : Nat) := by decide +kernel
  have hInt3 : (-78548749221 : Int) * 97954434107171592483339 ≤ (-6997832569763630066644 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-6997832569763630066644 : Int) * 1099511627776 < ((-78548749221 : Int)+1) * 97954434107171592483339 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G021082P02AtanRatio) = N3.frac (-78548749221) 1099511627776 := root129_rdn_cert (-78548749221 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G021082P02AtanDown = N3.frac (-78548749221) (1099511627776) := by simp only [q11EdgeS005G021082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-78548749221 : Int) * 1099511627776 = (-78548749221 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G021082P02AtanRatio) = q11EdgeS005G021082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G021082P02AtanUp_exact : rup q11EdgeS005G021082P02AtanRatio = q11EdgeS005G021082P02AtanUp := by
  have hBridge1 : q11EdgeS005G021082P02AtanRatio = N3.frac (-6997832569763630066644) (97954434107171592483339) := by simp only [q11EdgeS005G021082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (97954434107171592483339 : Nat) := by decide +kernel
  have hInt3 : ((-78548749220 : Int)-1) * 97954434107171592483339 < (-6997832569763630066644 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-6997832569763630066644 : Int) * 1099511627776 ≤ (-78548749220 : Int) * 97954434107171592483339 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G021082P02AtanRatio) = N3.frac (-78548749220) 1099511627776 := root129_rup_cert (-78548749220 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G021082P02AtanUp = N3.frac (-19637187305) (274877906944) := by simp only [q11EdgeS005G021082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-78548749220 : Int) * 274877906944 = (-19637187305 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G021082P02AtanRatio) = q11EdgeS005G021082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G021082P02AtanH0 : Rat := ((992480078899794056291652158976694735075829262715030748306239149667604466782178844741518663321191546626612081920137314049077 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G021082P02AtanH1 : Rat := ((819845956740246476592716356238381993335331825856326022042530174439430930658156998552017100026825289 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G021082P02AtanH2 : Rat := ((135553231421603761618459531410187821032164052952468527515381078068819929477 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G021082P02AtanH3 : Rat := ((16012968949506738993635007561831199353150564706455 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G021082P02AtanH4 : Rat := ((13242654861723268988806367 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G021082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G021082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G021082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G021082P02AtanP1 : Rat := ((6169906004183548106841 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G021082P02AtanP2 : Rat := ((38067740100460197148875928654252915150999281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G021082P02AtanP3 : Rat := ((234874378211528195179027962394500503860336937860754447676902181321 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G021082P02AtanP4 : Rat := ((1449152836356185340916551499728319000913030359043429239904147155996200537109012862516961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G021082P02AtanP5 : Rat := ((8941136786013646677094261257234708976097999772549245036924533862965432117884700172931970903887150401802630201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G021082P02AtanP6 : Rat := ((55165973540251990589017759979728341441490624636400598716526145702983046200124948964176039417707204774224442524298732051127961305041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G021082P02AtanH6_exact : hsum (-q11EdgeS005G021082P02AtanDown ^ 2) 6 0 = q11EdgeS005G021082P02AtanH6 := by
  have hBridge1 : q11EdgeS005G021082P02AtanDown = N3.frac (-78548749221) (1099511627776) := by simp only [q11EdgeS005G021082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-78548749221 : Int) * (-78548749221 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6169906004183548106841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082P02AtanDown * q11EdgeS005G021082P02AtanDown) = N3.frac (6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P02AtanDown ^ 2) = (q11EdgeS005G021082P02AtanDown * q11EdgeS005G021082P02AtanDown) := pow_two q11EdgeS005G021082P02AtanDown
  have hBridge8 : (q11EdgeS005G021082P02AtanDown ^ 2) = N3.frac (6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P02AtanDown ^ 2)) = N3.frac (-6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G021082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G021082P02AtanH5_exact : hsum (-q11EdgeS005G021082P02AtanDown ^ 2) 5 1 = q11EdgeS005G021082P02AtanH5 := by
  have hBridge1 : q11EdgeS005G021082P02AtanDown = N3.frac (-78548749221) (1099511627776) := by simp only [q11EdgeS005G021082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-78548749221 : Int) * (-78548749221 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6169906004183548106841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082P02AtanDown * q11EdgeS005G021082P02AtanDown) = N3.frac (6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P02AtanDown ^ 2) = (q11EdgeS005G021082P02AtanDown * q11EdgeS005G021082P02AtanDown) := pow_two q11EdgeS005G021082P02AtanDown
  have hBridge8 : (q11EdgeS005G021082P02AtanDown ^ 2) = N3.frac (6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P02AtanDown ^ 2)) = N3.frac (-6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-6169906004183548106841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P02AtanDown ^ 2)) * q11EdgeS005G021082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G021082P02AtanDown ^ 2)) * q11EdgeS005G021082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G021082P02AtanDown ^ 2)) * q11EdgeS005G021082P02AtanH6)) = q11EdgeS005G021082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P02AtanDown ^ 2) 5 0 q11EdgeS005G021082P02AtanH6 q11EdgeS005G021082P02AtanH5 q11EdgeS005G021082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8af02937a7cd9e50 : q11EdgeS005G021082P02AtanH4 = N3.frac (13242654861723268988806367) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G021082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P02AtanH4_exact : hsum (-q11EdgeS005G021082P02AtanDown ^ 2) 4 2 = q11EdgeS005G021082P02AtanH4 := by
  have hBridge1 : q11EdgeS005G021082P02AtanDown = N3.frac (-78548749221) (1099511627776) := by simp only [q11EdgeS005G021082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-78548749221 : Int) * (-78548749221 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6169906004183548106841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082P02AtanDown * q11EdgeS005G021082P02AtanDown) = N3.frac (6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P02AtanDown ^ 2) = (q11EdgeS005G021082P02AtanDown * q11EdgeS005G021082P02AtanDown) := pow_two q11EdgeS005G021082P02AtanDown
  have hBridge8 : (q11EdgeS005G021082P02AtanDown ^ 2) = N3.frac (6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P02AtanDown ^ 2)) = N3.frac (-6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P02AtanH4 = N3.frac (13242654861723268988806367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8af02937a7cd9e50
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6169906004183548106841 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6169906004183548106841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P02AtanDown ^ 2)) * q11EdgeS005G021082P02AtanH5) = N3.frac (-6169906004183548106841) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6169906004183548106841 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13242654861723268988806367 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G021082P02AtanDown ^ 2)) * q11EdgeS005G021082P02AtanH5)) = N3.frac (13242654861723268988806367) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13242654861723268988806367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13242654861723268988806367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G021082P02AtanDown ^ 2)) * q11EdgeS005G021082P02AtanH5)) = q11EdgeS005G021082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P02AtanDown ^ 2) 4 1 q11EdgeS005G021082P02AtanH5 q11EdgeS005G021082P02AtanH4 q11EdgeS005G021082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_43b73b7d1cc2a744 : q11EdgeS005G021082P02AtanH3 = N3.frac (16012968949506738993635007561831199353150564706455) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G021082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P02AtanH3_exact : hsum (-q11EdgeS005G021082P02AtanDown ^ 2) 3 3 = q11EdgeS005G021082P02AtanH3 := by
  have hBridge1 : q11EdgeS005G021082P02AtanDown = N3.frac (-78548749221) (1099511627776) := by simp only [q11EdgeS005G021082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-78548749221 : Int) * (-78548749221 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6169906004183548106841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082P02AtanDown * q11EdgeS005G021082P02AtanDown) = N3.frac (6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P02AtanDown ^ 2) = (q11EdgeS005G021082P02AtanDown * q11EdgeS005G021082P02AtanDown) := pow_two q11EdgeS005G021082P02AtanDown
  have hBridge8 : (q11EdgeS005G021082P02AtanDown ^ 2) = N3.frac (6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P02AtanDown ^ 2)) = N3.frac (-6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P02AtanH3 = N3.frac (16012968949506738993635007561831199353150564706455) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_43b73b7d1cc2a744
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P02AtanH4 = N3.frac (13242654861723268988806367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8af02937a7cd9e50
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6169906004183548106841 : Int) * (13242654861723268988806367 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-9078437304741872372217942578273409009241895183 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P02AtanDown ^ 2)) * q11EdgeS005G021082P02AtanH4) = N3.frac (-9078437304741872372217942578273409009241895183) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-9078437304741872372217942578273409009241895183 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16012968949506738993635007561831199353150564706455 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G021082P02AtanDown ^ 2)) * q11EdgeS005G021082P02AtanH4)) = N3.frac (16012968949506738993635007561831199353150564706455) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16012968949506738993635007561831199353150564706455 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16012968949506738993635007561831199353150564706455 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G021082P02AtanDown ^ 2)) * q11EdgeS005G021082P02AtanH4)) = q11EdgeS005G021082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P02AtanDown ^ 2) 3 2 q11EdgeS005G021082P02AtanH4 q11EdgeS005G021082P02AtanH3 q11EdgeS005G021082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2579e03768171b9b : q11EdgeS005G021082P02AtanH2 = N3.frac (135553231421603761618459531410187821032164052952468527515381078068819929477) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G021082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P02AtanH2_exact : hsum (-q11EdgeS005G021082P02AtanDown ^ 2) 2 4 = q11EdgeS005G021082P02AtanH2 := by
  have hBridge1 : q11EdgeS005G021082P02AtanDown = N3.frac (-78548749221) (1099511627776) := by simp only [q11EdgeS005G021082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-78548749221 : Int) * (-78548749221 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6169906004183548106841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082P02AtanDown * q11EdgeS005G021082P02AtanDown) = N3.frac (6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P02AtanDown ^ 2) = (q11EdgeS005G021082P02AtanDown * q11EdgeS005G021082P02AtanDown) := pow_two q11EdgeS005G021082P02AtanDown
  have hBridge8 : (q11EdgeS005G021082P02AtanDown ^ 2) = N3.frac (6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P02AtanDown ^ 2)) = N3.frac (-6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P02AtanH2 = N3.frac (135553231421603761618459531410187821032164052952468527515381078068819929477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2579e03768171b9b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P02AtanH3 = N3.frac (16012968949506738993635007561831199353150564706455) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_43b73b7d1cc2a744
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-6169906004183548106841 : Int) * (16012968949506738993635007561831199353150564706455 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-98798513266366351890875229403380937310441421390826451996519886142358655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P02AtanDown ^ 2)) * q11EdgeS005G021082P02AtanH3) = N3.frac (-98798513266366351890875229403380937310441421390826451996519886142358655) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-98798513266366351890875229403380937310441421390826451996519886142358655 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135553231421603761618459531410187821032164052952468527515381078068819929477 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G021082P02AtanDown ^ 2)) * q11EdgeS005G021082P02AtanH3)) = N3.frac (135553231421603761618459531410187821032164052952468527515381078068819929477) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135553231421603761618459531410187821032164052952468527515381078068819929477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135553231421603761618459531410187821032164052952468527515381078068819929477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G021082P02AtanDown ^ 2)) * q11EdgeS005G021082P02AtanH3)) = q11EdgeS005G021082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P02AtanDown ^ 2) 2 3 q11EdgeS005G021082P02AtanH3 q11EdgeS005G021082P02AtanH2 q11EdgeS005G021082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_09da91707f035a2d : q11EdgeS005G021082P02AtanH1 = N3.frac (819845956740246476592716356238381993335331825856326022042530174439430930658156998552017100026825289) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G021082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P02AtanH1_exact : hsum (-q11EdgeS005G021082P02AtanDown ^ 2) 1 5 = q11EdgeS005G021082P02AtanH1 := by
  have hBridge1 : q11EdgeS005G021082P02AtanDown = N3.frac (-78548749221) (1099511627776) := by simp only [q11EdgeS005G021082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-78548749221 : Int) * (-78548749221 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6169906004183548106841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082P02AtanDown * q11EdgeS005G021082P02AtanDown) = N3.frac (6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P02AtanDown ^ 2) = (q11EdgeS005G021082P02AtanDown * q11EdgeS005G021082P02AtanDown) := pow_two q11EdgeS005G021082P02AtanDown
  have hBridge8 : (q11EdgeS005G021082P02AtanDown ^ 2) = N3.frac (6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P02AtanDown ^ 2)) = N3.frac (-6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P02AtanH1 = N3.frac (819845956740246476592716356238381993335331825856326022042530174439430930658156998552017100026825289) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_09da91707f035a2d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P02AtanH2 = N3.frac (135553231421603761618459531410187821032164052952468527515381078068819929477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2579e03768171b9b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6169906004183548106841 : Int) * (135553231421603761618459531410187821032164052952468527515381078068819929477 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-836350696434635043122333545631856928903138416995098129026948190707887922463204402274434481252157 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P02AtanDown ^ 2)) * q11EdgeS005G021082P02AtanH2) = N3.frac (-836350696434635043122333545631856928903138416995098129026948190707887922463204402274434481252157) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-836350696434635043122333545631856928903138416995098129026948190707887922463204402274434481252157 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (819845956740246476592716356238381993335331825856326022042530174439430930658156998552017100026825289 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G021082P02AtanDown ^ 2)) * q11EdgeS005G021082P02AtanH2)) = N3.frac (819845956740246476592716356238381993335331825856326022042530174439430930658156998552017100026825289) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (819845956740246476592716356238381993335331825856326022042530174439430930658156998552017100026825289 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (819845956740246476592716356238381993335331825856326022042530174439430930658156998552017100026825289 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G021082P02AtanDown ^ 2)) * q11EdgeS005G021082P02AtanH2)) = q11EdgeS005G021082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P02AtanDown ^ 2) 1 4 q11EdgeS005G021082P02AtanH2 q11EdgeS005G021082P02AtanH1 q11EdgeS005G021082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_88e834f674a4b64e : q11EdgeS005G021082P02AtanH0 = N3.frac (992480078899794056291652158976694735075829262715030748306239149667604466782178844741518663321191546626612081920137314049077) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G021082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P02AtanH0_exact : hsum (-q11EdgeS005G021082P02AtanDown ^ 2) 0 6 = q11EdgeS005G021082P02AtanH0 := by
  have hBridge1 : q11EdgeS005G021082P02AtanDown = N3.frac (-78548749221) (1099511627776) := by simp only [q11EdgeS005G021082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-78548749221 : Int) * (-78548749221 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6169906004183548106841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082P02AtanDown * q11EdgeS005G021082P02AtanDown) = N3.frac (6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P02AtanDown ^ 2) = (q11EdgeS005G021082P02AtanDown * q11EdgeS005G021082P02AtanDown) := pow_two q11EdgeS005G021082P02AtanDown
  have hBridge8 : (q11EdgeS005G021082P02AtanDown ^ 2) = N3.frac (6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P02AtanDown ^ 2)) = N3.frac (-6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P02AtanH0 = N3.frac (992480078899794056291652158976694735075829262715030748306239149667604466782178844741518663321191546626612081920137314049077) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_88e834f674a4b64e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P02AtanH1 = N3.frac (819845956740246476592716356238381993335331825856326022042530174439430930658156998552017100026825289) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_09da91707f035a2d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6169906004183548106841 : Int) * (819845956740246476592716356238381993335331825856326022042530174439430930658156998552017100026825289 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1686124163665750725876722244464836541107467524220304133564702600544867694305015190894797691661518476210639289370470900683 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P02AtanDown ^ 2)) * q11EdgeS005G021082P02AtanH1) = N3.frac (-1686124163665750725876722244464836541107467524220304133564702600544867694305015190894797691661518476210639289370470900683) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1686124163665750725876722244464836541107467524220304133564702600544867694305015190894797691661518476210639289370470900683 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992480078899794056291652158976694735075829262715030748306239149667604466782178844741518663321191546626612081920137314049077 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G021082P02AtanDown ^ 2)) * q11EdgeS005G021082P02AtanH1)) = N3.frac (992480078899794056291652158976694735075829262715030748306239149667604466782178844741518663321191546626612081920137314049077) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992480078899794056291652158976694735075829262715030748306239149667604466782178844741518663321191546626612081920137314049077 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992480078899794056291652158976694735075829262715030748306239149667604466782178844741518663321191546626612081920137314049077 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G021082P02AtanDown ^ 2)) * q11EdgeS005G021082P02AtanH1)) = q11EdgeS005G021082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P02AtanDown ^ 2) 0 5 q11EdgeS005G021082P02AtanH1 q11EdgeS005G021082P02AtanH0 q11EdgeS005G021082P02AtanH1_exact hBridge33
theorem q11EdgeS005G021082P02AtanP0_exact : (q11EdgeS005G021082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G021082P02AtanP0 := by
  have hBridge1 : q11EdgeS005G021082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G021082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4a7648e3e9e3408f : q11EdgeS005G021082P02AtanP1 = N3.frac (6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G021082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P02AtanP1_exact : (q11EdgeS005G021082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G021082P02AtanP1 := by
  have hBridge1 : q11EdgeS005G021082P02AtanP1 = N3.frac (6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4a7648e3e9e3408f
  have hBridge2 : q11EdgeS005G021082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P02AtanDown = N3.frac (-78548749221) (1099511627776) := by simp only [q11EdgeS005G021082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-78548749221 : Int) * (-78548749221 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6169906004183548106841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082P02AtanDown * q11EdgeS005G021082P02AtanDown) = N3.frac (6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P02AtanDown ^ 2) = (q11EdgeS005G021082P02AtanDown * q11EdgeS005G021082P02AtanDown) := pow_two q11EdgeS005G021082P02AtanDown
  have hBridge10 : (q11EdgeS005G021082P02AtanDown ^ 2) = N3.frac (6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6169906004183548106841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6169906004183548106841 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P02AtanP0 * (q11EdgeS005G021082P02AtanDown ^ 2)) = N3.frac (6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6169906004183548106841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6169906004183548106841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P02AtanP0 * (q11EdgeS005G021082P02AtanDown ^ 2)) = q11EdgeS005G021082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P02AtanDown ^ 2) 0 q11EdgeS005G021082P02AtanP0 q11EdgeS005G021082P02AtanP1 q11EdgeS005G021082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1ebae2d942b725e0 : q11EdgeS005G021082P02AtanP2 = N3.frac (38067740100460197148875928654252915150999281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G021082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P02AtanP2_exact : (q11EdgeS005G021082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G021082P02AtanP2 := by
  have hBridge1 : q11EdgeS005G021082P02AtanP2 = N3.frac (38067740100460197148875928654252915150999281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1ebae2d942b725e0
  have hBridge2 : q11EdgeS005G021082P02AtanP1 = N3.frac (6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4a7648e3e9e3408f
  have hBridge3 : q11EdgeS005G021082P02AtanDown = N3.frac (-78548749221) (1099511627776) := by simp only [q11EdgeS005G021082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-78548749221 : Int) * (-78548749221 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6169906004183548106841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082P02AtanDown * q11EdgeS005G021082P02AtanDown) = N3.frac (6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P02AtanDown ^ 2) = (q11EdgeS005G021082P02AtanDown * q11EdgeS005G021082P02AtanDown) := pow_two q11EdgeS005G021082P02AtanDown
  have hBridge10 : (q11EdgeS005G021082P02AtanDown ^ 2) = N3.frac (6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6169906004183548106841 : Int) * (6169906004183548106841 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (38067740100460197148875928654252915150999281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P02AtanP1 * (q11EdgeS005G021082P02AtanDown ^ 2)) = N3.frac (38067740100460197148875928654252915150999281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38067740100460197148875928654252915150999281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (38067740100460197148875928654252915150999281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P02AtanP1 * (q11EdgeS005G021082P02AtanDown ^ 2)) = q11EdgeS005G021082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P02AtanDown ^ 2) 1 q11EdgeS005G021082P02AtanP1 q11EdgeS005G021082P02AtanP2 q11EdgeS005G021082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_65ad00db1e8107f8 : q11EdgeS005G021082P02AtanP3 = N3.frac (234874378211528195179027962394500503860336937860754447676902181321) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G021082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P02AtanP3_exact : (q11EdgeS005G021082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G021082P02AtanP3 := by
  have hBridge1 : q11EdgeS005G021082P02AtanP3 = N3.frac (234874378211528195179027962394500503860336937860754447676902181321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_65ad00db1e8107f8
  have hBridge2 : q11EdgeS005G021082P02AtanP2 = N3.frac (38067740100460197148875928654252915150999281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1ebae2d942b725e0
  have hBridge3 : q11EdgeS005G021082P02AtanDown = N3.frac (-78548749221) (1099511627776) := by simp only [q11EdgeS005G021082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-78548749221 : Int) * (-78548749221 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6169906004183548106841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082P02AtanDown * q11EdgeS005G021082P02AtanDown) = N3.frac (6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P02AtanDown ^ 2) = (q11EdgeS005G021082P02AtanDown * q11EdgeS005G021082P02AtanDown) := pow_two q11EdgeS005G021082P02AtanDown
  have hBridge10 : (q11EdgeS005G021082P02AtanDown ^ 2) = N3.frac (6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38067740100460197148875928654252915150999281 : Int) * (6169906004183548106841 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (234874378211528195179027962394500503860336937860754447676902181321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P02AtanP2 * (q11EdgeS005G021082P02AtanDown ^ 2)) = N3.frac (234874378211528195179027962394500503860336937860754447676902181321) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (234874378211528195179027962394500503860336937860754447676902181321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (234874378211528195179027962394500503860336937860754447676902181321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P02AtanP2 * (q11EdgeS005G021082P02AtanDown ^ 2)) = q11EdgeS005G021082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P02AtanDown ^ 2) 2 q11EdgeS005G021082P02AtanP2 q11EdgeS005G021082P02AtanP3 q11EdgeS005G021082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_204a4610c3c93966 : q11EdgeS005G021082P02AtanP4 = N3.frac (1449152836356185340916551499728319000913030359043429239904147155996200537109012862516961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G021082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P02AtanP4_exact : (q11EdgeS005G021082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G021082P02AtanP4 := by
  have hBridge1 : q11EdgeS005G021082P02AtanP4 = N3.frac (1449152836356185340916551499728319000913030359043429239904147155996200537109012862516961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_204a4610c3c93966
  have hBridge2 : q11EdgeS005G021082P02AtanP3 = N3.frac (234874378211528195179027962394500503860336937860754447676902181321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_65ad00db1e8107f8
  have hBridge3 : q11EdgeS005G021082P02AtanDown = N3.frac (-78548749221) (1099511627776) := by simp only [q11EdgeS005G021082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-78548749221 : Int) * (-78548749221 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6169906004183548106841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082P02AtanDown * q11EdgeS005G021082P02AtanDown) = N3.frac (6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P02AtanDown ^ 2) = (q11EdgeS005G021082P02AtanDown * q11EdgeS005G021082P02AtanDown) := pow_two q11EdgeS005G021082P02AtanDown
  have hBridge10 : (q11EdgeS005G021082P02AtanDown ^ 2) = N3.frac (6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (234874378211528195179027962394500503860336937860754447676902181321 : Int) * (6169906004183548106841 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1449152836356185340916551499728319000913030359043429239904147155996200537109012862516961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P02AtanP3 * (q11EdgeS005G021082P02AtanDown ^ 2)) = N3.frac (1449152836356185340916551499728319000913030359043429239904147155996200537109012862516961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1449152836356185340916551499728319000913030359043429239904147155996200537109012862516961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1449152836356185340916551499728319000913030359043429239904147155996200537109012862516961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P02AtanP3 * (q11EdgeS005G021082P02AtanDown ^ 2)) = q11EdgeS005G021082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P02AtanDown ^ 2) 3 q11EdgeS005G021082P02AtanP3 q11EdgeS005G021082P02AtanP4 q11EdgeS005G021082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_93d6246f750376dd : q11EdgeS005G021082P02AtanP5 = N3.frac (8941136786013646677094261257234708976097999772549245036924533862965432117884700172931970903887150401802630201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G021082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P02AtanP5_exact : (q11EdgeS005G021082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G021082P02AtanP5 := by
  have hBridge1 : q11EdgeS005G021082P02AtanP5 = N3.frac (8941136786013646677094261257234708976097999772549245036924533862965432117884700172931970903887150401802630201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_93d6246f750376dd
  have hBridge2 : q11EdgeS005G021082P02AtanP4 = N3.frac (1449152836356185340916551499728319000913030359043429239904147155996200537109012862516961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_204a4610c3c93966
  have hBridge3 : q11EdgeS005G021082P02AtanDown = N3.frac (-78548749221) (1099511627776) := by simp only [q11EdgeS005G021082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-78548749221 : Int) * (-78548749221 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6169906004183548106841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082P02AtanDown * q11EdgeS005G021082P02AtanDown) = N3.frac (6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P02AtanDown ^ 2) = (q11EdgeS005G021082P02AtanDown * q11EdgeS005G021082P02AtanDown) := pow_two q11EdgeS005G021082P02AtanDown
  have hBridge10 : (q11EdgeS005G021082P02AtanDown ^ 2) = N3.frac (6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1449152836356185340916551499728319000913030359043429239904147155996200537109012862516961 : Int) * (6169906004183548106841 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (8941136786013646677094261257234708976097999772549245036924533862965432117884700172931970903887150401802630201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P02AtanP4 * (q11EdgeS005G021082P02AtanDown ^ 2)) = N3.frac (8941136786013646677094261257234708976097999772549245036924533862965432117884700172931970903887150401802630201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8941136786013646677094261257234708976097999772549245036924533862965432117884700172931970903887150401802630201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (8941136786013646677094261257234708976097999772549245036924533862965432117884700172931970903887150401802630201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P02AtanP4 * (q11EdgeS005G021082P02AtanDown ^ 2)) = q11EdgeS005G021082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P02AtanDown ^ 2) 4 q11EdgeS005G021082P02AtanP4 q11EdgeS005G021082P02AtanP5 q11EdgeS005G021082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5186110b10c2fdc0 : q11EdgeS005G021082P02AtanP6 = N3.frac (55165973540251990589017759979728341441490624636400598716526145702983046200124948964176039417707204774224442524298732051127961305041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G021082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P02AtanP6_exact : (q11EdgeS005G021082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G021082P02AtanP6 := by
  have hBridge1 : q11EdgeS005G021082P02AtanP6 = N3.frac (55165973540251990589017759979728341441490624636400598716526145702983046200124948964176039417707204774224442524298732051127961305041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5186110b10c2fdc0
  have hBridge2 : q11EdgeS005G021082P02AtanP5 = N3.frac (8941136786013646677094261257234708976097999772549245036924533862965432117884700172931970903887150401802630201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_93d6246f750376dd
  have hBridge3 : q11EdgeS005G021082P02AtanDown = N3.frac (-78548749221) (1099511627776) := by simp only [q11EdgeS005G021082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-78548749221 : Int) * (-78548749221 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6169906004183548106841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082P02AtanDown * q11EdgeS005G021082P02AtanDown) = N3.frac (6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P02AtanDown ^ 2) = (q11EdgeS005G021082P02AtanDown * q11EdgeS005G021082P02AtanDown) := pow_two q11EdgeS005G021082P02AtanDown
  have hBridge10 : (q11EdgeS005G021082P02AtanDown ^ 2) = N3.frac (6169906004183548106841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8941136786013646677094261257234708976097999772549245036924533862965432117884700172931970903887150401802630201 : Int) * (6169906004183548106841 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (55165973540251990589017759979728341441490624636400598716526145702983046200124948964176039417707204774224442524298732051127961305041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P02AtanP5 * (q11EdgeS005G021082P02AtanDown ^ 2)) = N3.frac (55165973540251990589017759979728341441490624636400598716526145702983046200124948964176039417707204774224442524298732051127961305041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55165973540251990589017759979728341441490624636400598716526145702983046200124948964176039417707204774224442524298732051127961305041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (55165973540251990589017759979728341441490624636400598716526145702983046200124948964176039417707204774224442524298732051127961305041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P02AtanP5 * (q11EdgeS005G021082P02AtanDown ^ 2)) = q11EdgeS005G021082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P02AtanDown ^ 2) 5 q11EdgeS005G021082P02AtanP5 q11EdgeS005G021082P02AtanP6 q11EdgeS005G021082P02AtanP5_exact hBridge19
def q11EdgeS005G021082P02AtanSeries : QI := ⟨((-1225191789237479412069895887634474213700339765750717127836726054517019599886048451125684023393551817235152688679968667660179922951071081643092395086681538915381 : Rat) / (5005 * 2 ^ 520)), ((-1225191789221851723997534064423537719002983838994762986822974253705268276729774388314914453495721494773996410123860879973678613358116229834426854612531621827531 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G021082P02AtanShifted : QI := ⟨((284512988727961869039435093902855374910301908498223992500440394846655635290118273082172450688022381915636634517760391320097649079671374612938560245464792645997479138948021211 : Rat) / (477313995361328125 * 2 ^ 520)), ((284512988729452241516653734754819390520123260527581570212135620036719928839683908040820485120503727187894409782273251402167301411163723617983624792439785292227407442818892837 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G021082P02AtanPositive : QI := ⟨((284512988727961869039435093902855374910301908498223992500440394846655635290118273082172450688022381915636634517760391320097649079671374612938560245464792645997479138948021211 : Rat) / (477313995361328125 * 2 ^ 520)), ((284512988729452241516653734754819390520123260527581570212135620036719928839683908040820485120503727187894409782273251402167301411163723617983624792439785292227407442818892837 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G021082P02AtanValue : QI := ⟨((-190941359569 : Rat) / 1099511627776), ((-190941359567 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7d6aa093d0b775a6 : q11EdgeS005G021082P02AtanSeries.lo = N3.frac (-1225191789237479412069895887634474213700339765750717127836726054517019599886048451125684023393551817235152688679968667660179922951071081643092395086681538915381) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_96f29a47cad209bf : q11EdgeS005G021082P02AtanSeries.hi = N3.frac (-1225191789221851723997534064423537719002983838994762986822974253705268276729774388314914453495721494773996410123860879973678613358116229834426854612531621827531) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P02AtanSeries_exact : atser q11EdgeS005G021082P02AtanRatio = q11EdgeS005G021082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G021082P02AtanRatio q11EdgeS005G021082P02AtanDown q11EdgeS005G021082P02AtanUp q11EdgeS005G021082P02AtanH0 q11EdgeS005G021082P02AtanP6 q11EdgeS005G021082P02AtanSeries
    q11EdgeS005G021082P02AtanDown_exact q11EdgeS005G021082P02AtanUp_exact q11EdgeS005G021082P02AtanH0_exact q11EdgeS005G021082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P02AtanDown = N3.frac (-78548749221) (1099511627776) := by simp only [q11EdgeS005G021082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G021082P02AtanUp = N3.frac (-19637187305) (274877906944) := by simp only [q11EdgeS005G021082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G021082P02AtanH0 = N3.frac (992480078899794056291652158976694735075829262715030748306239149667604466782178844741518663321191546626612081920137314049077) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_88e834f674a4b64e
  have hBridge7 : q11EdgeS005G021082P02AtanP6 = N3.frac (55165973540251990589017759979728341441490624636400598716526145702983046200124948964176039417707204774224442524298732051127961305041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5186110b10c2fdc0
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-78548749221 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G021082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-78548749221 : Int) * (992480078899794056291652158976694735075829262715030748306239149667604466782178844741518663321191546626612081920137314049077 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-77958068824338216916199342671223618728942345175616275836010749476892948769092790907573044051907405770878880947593574031125469359519017 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G021082P02AtanDown * q11EdgeS005G021082P02AtanH0) = N3.frac (-77958068824338216916199342671223618728942345175616275836010749476892948769092790907573044051907405770878880947593574031125469359519017) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G021082P02AtanDown) = N3.frac (78548749221) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-78548749221) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (78548749221 : Int) * (55165973540251990589017759979728341441490624636400598716526145702983046200124948964176039417707204774224442524298732051127961305041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4333218221145575157922808105362851535593908718987274936678666687113322047588271595052487433118494094615449660609669302772325182730657392123061 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G021082P02AtanDown) * q11EdgeS005G021082P02AtanP6) = N3.frac (4333218221145575157922808105362851535593908718987274936678666687113322047588271595052487433118494094615449660609669302772325182730657392123061) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (4333218221145575157922808105362851535593908718987274936678666687113322047588271595052487433118494094615449660609669302772325182730657392123061 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4333218221145575157922808105362851535593908718987274936678666687113322047588271595052487433118494094615449660609669302772325182730657392123061 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G021082P02AtanDown) * q11EdgeS005G021082P02AtanP6) / (13 : Rat)) = N3.frac (4333218221145575157922808105362851535593908718987274936678666687113322047588271595052487433118494094615449660609669302772325182730657392123061) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-77958068824338216916199342671223618728942345175616275836010749476892948769092790907573044051907405770878880947593574031125469359519017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4333218221145575157922808105362851535593908718987274936678666687113322047588271595052487433118494094615449660609669302772325182730657392123061 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1225191789237479412069895887634474213700339765750717127836726054517019599886048451125684023393551817235152688679968667660179922951071081643092395086681538915381 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G021082P02AtanDown * q11EdgeS005G021082P02AtanH0) - (((-q11EdgeS005G021082P02AtanDown) * q11EdgeS005G021082P02AtanP6) / (13 : Rat))) = N3.frac (-1225191789237479412069895887634474213700339765750717127836726054517019599886048451125684023393551817235152688679968667660179922951071081643092395086681538915381) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-77958068824338216916199342671223618728942345175616275836010749476892948769092790907573044051907405770878880947593574031125469359519017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4333218221145575157922808105362851535593908718987274936678666687113322047588271595052487433118494094615449660609669302772325182730657392123061 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1225191789237476075491865605541602613138098636355034720527012434315318357312699373867707380424423626819829187439515813763941253505707946952701692480489604158411 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G021082P02AtanDown * q11EdgeS005G021082P02AtanH0) + (((-q11EdgeS005G021082P02AtanDown) * q11EdgeS005G021082P02AtanP6) / (13 : Rat))) = N3.frac (-1225191789237476075491865605541602613138098636355034720527012434315318357312699373867707380424423626819829187439515813763941253505707946952701692480489604158411) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-19637187305 : Int) * 1099511627776 - (-78548749221 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G021082P02AtanUp - q11EdgeS005G021082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1225191789237476075491865605541602613138098636355034720527012434315318357312699373867707380424423626819829187439515813763941253505707946952701692480489604158411 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1225191789221851723997534064423537719002983838994762986822974253705268276729774388314914453495721494773996410123860879973678613358116229834426854612531621827531 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G021082P02AtanDown * q11EdgeS005G021082P02AtanH0) + (((-q11EdgeS005G021082P02AtanDown) * q11EdgeS005G021082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G021082P02AtanUp - q11EdgeS005G021082P02AtanDown)) = N3.frac (-1225191789221851723997534064423537719002983838994762986822974253705268276729774388314914453495721494773996410123860879973678613358116229834426854612531621827531) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G021082P02AtanSeries.lo = N3.frac (-1225191789237479412069895887634474213700339765750717127836726054517019599886048451125684023393551817235152688679968667660179922951071081643092395086681538915381) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d6aa093d0b775a6
  have hBridge53 : q11EdgeS005G021082P02AtanSeries.hi = N3.frac (-1225191789221851723997534064423537719002983838994762986822974253705268276729774388314914453495721494773996410123860879973678613358116229834426854612531621827531) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96f29a47cad209bf
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1225191789237479412069895887634474213700339765750717127836726054517019599886048451125684023393551817235152688679968667660179922951071081643092395086681538915381 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1225191789237479412069895887634474213700339765750717127836726054517019599886048451125684023393551817235152688679968667660179922951071081643092395086681538915381 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G021082P02AtanDown * q11EdgeS005G021082P02AtanH0) - (((-q11EdgeS005G021082P02AtanDown) * q11EdgeS005G021082P02AtanP6) / (13 : Rat))) = q11EdgeS005G021082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1225191789221851723997534064423537719002983838994762986822974253705268276729774388314914453495721494773996410123860879973678613358116229834426854612531621827531 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1225191789221851723997534064423537719002983838994762986822974253705268276729774388314914453495721494773996410123860879973678613358116229834426854612531621827531 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G021082P02AtanDown * q11EdgeS005G021082P02AtanH0) + (((-q11EdgeS005G021082P02AtanDown) * q11EdgeS005G021082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G021082P02AtanUp - q11EdgeS005G021082P02AtanDown)) = q11EdgeS005G021082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_a7bff6725ab9dd39 : q11EdgeS005G021082P02AtanShifted.lo = N3.frac (284512988727961869039435093902855374910301908498223992500440394846655635290118273082172450688022381915636634517760391320097649079671374612938560245464792645997479138948021211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d28fdcc6d5412c70 : q11EdgeS005G021082P02AtanShifted.hi = N3.frac (284512988729452241516653734754819390520123260527581570212135620036719928839683908040820485120503727187894409782273251402167301411163723617983624792439785292227407442818892837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P02AtanShifted_exact : atanS q11EdgeS005G021082P02AtanReduced = q11EdgeS005G021082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G021082P02AtanReduced q11EdgeS005G021082P02AtanRatio q11EdgeS005G021082P02AtanIndex q11EdgeS005G021082P02AtanSeries q11EdgeS005G021082P02AtanShifted
    q11EdgeS005G021082P02AtanIndex_exact q11EdgeS005G021082P02AtanRatio_exact q11EdgeS005G021082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G021082P02AtanSeries.lo = N3.frac (-1225191789237479412069895887634474213700339765750717127836726054517019599886048451125684023393551817235152688679968667660179922951071081643092395086681538915381) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d6aa093d0b775a6
  have hBridge9 : q11EdgeS005G021082P02AtanSeries.hi = N3.frac (-1225191789221851723997534064423537719002983838994762986822974253705268276729774388314914453495721494773996410123860879973678613358116229834426854612531621827531) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96f29a47cad209bf
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1225191789237479412069895887634474213700339765750717127836726054517019599886048451125684023393551817235152688679968667660179922951071081643092395086681538915381 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (284512988727961869039435093902855374910301908498223992500440394846655635290118273082172450688022381915636634517760391320097649079671374612938560245464792645997479138948021211 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G021082P02AtanSeries.lo) = N3.frac (284512988727961869039435093902855374910301908498223992500440394846655635290118273082172450688022381915636634517760391320097649079671374612938560245464792645997479138948021211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1225191789221851723997534064423537719002983838994762986822974253705268276729774388314914453495721494773996410123860879973678613358116229834426854612531621827531 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (284512988729452241516653734754819390520123260527581570212135620036719928839683908040820485120503727187894409782273251402167301411163723617983624792439785292227407442818892837 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G021082P02AtanSeries.hi) = N3.frac (284512988729452241516653734754819390520123260527581570212135620036719928839683908040820485120503727187894409782273251402167301411163723617983624792439785292227407442818892837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G021082P02AtanShifted.lo = N3.frac (284512988727961869039435093902855374910301908498223992500440394846655635290118273082172450688022381915636634517760391320097649079671374612938560245464792645997479138948021211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7bff6725ab9dd39
  have hBridge21 : q11EdgeS005G021082P02AtanShifted.hi = N3.frac (284512988729452241516653734754819390520123260527581570212135620036719928839683908040820485120503727187894409782273251402167301411163723617983624792439785292227407442818892837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d28fdcc6d5412c70
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (284512988727961869039435093902855374910301908498223992500440394846655635290118273082172450688022381915636634517760391320097649079671374612938560245464792645997479138948021211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (284512988727961869039435093902855374910301908498223992500440394846655635290118273082172450688022381915636634517760391320097649079671374612938560245464792645997479138948021211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G021082P02AtanSeries.lo) = q11EdgeS005G021082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (284512988729452241516653734754819390520123260527581570212135620036719928839683908040820485120503727187894409782273251402167301411163723617983624792439785292227407442818892837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (284512988729452241516653734754819390520123260527581570212135620036719928839683908040820485120503727187894409782273251402167301411163723617983624792439785292227407442818892837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G021082P02AtanSeries.hi) = q11EdgeS005G021082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G021082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ec9bddc94a02aea3 : q11EdgeS005G021082P02AtanPositive.lo = N3.frac (284512988727961869039435093902855374910301908498223992500440394846655635290118273082172450688022381915636634517760391320097649079671374612938560245464792645997479138948021211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b71c1cbc809229f6 : q11EdgeS005G021082P02AtanPositive.hi = N3.frac (284512988729452241516653734754819390520123260527581570212135620036719928839683908040820485120503727187894409782273251402167301411163723617983624792439785292227407442818892837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P02AtanPositive_exact : atanP q11EdgeS005G021082P02AtanMagnitude = q11EdgeS005G021082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G021082P02AtanMagnitude q11EdgeS005G021082P02AtanReduced q11EdgeS005G021082P02AtanShifted q11EdgeS005G021082P02AtanPositive
    q11EdgeS005G021082P02AtanReduced_exact q11EdgeS005G021082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P02AtanMagnitude = N3.frac (4115476695771592483339) (23459739352850000000000) := by simp only [q11EdgeS005G021082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (4115476695771592483339 : Int) * 1 ≤ (1 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G021082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082P02AtanShifted.lo = N3.frac (284512988727961869039435093902855374910301908498223992500440394846655635290118273082172450688022381915636634517760391320097649079671374612938560245464792645997479138948021211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7bff6725ab9dd39
  have hBridge10 : q11EdgeS005G021082P02AtanShifted.hi = N3.frac (284512988729452241516653734754819390520123260527581570212135620036719928839683908040820485120503727187894409782273251402167301411163723617983624792439785292227407442818892837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d28fdcc6d5412c70
  have hBridge11 : q11EdgeS005G021082P02AtanPositive.lo = N3.frac (284512988727961869039435093902855374910301908498223992500440394846655635290118273082172450688022381915636634517760391320097649079671374612938560245464792645997479138948021211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec9bddc94a02aea3
  have hBridge12 : q11EdgeS005G021082P02AtanPositive.hi = N3.frac (284512988729452241516653734754819390520123260527581570212135620036719928839683908040820485120503727187894409782273251402167301411163723617983624792439785292227407442818892837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b71c1cbc809229f6
  have hInt13 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (284512988727961869039435093902855374910301908498223992500440394846655635290118273082172450688022381915636634517760391320097649079671374612938560245464792645997479138948021211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (284512988727961869039435093902855374910301908498223992500440394846655635290118273082172450688022381915636634517760391320097649079671374612938560245464792645997479138948021211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G021082P02AtanShifted.lo = q11EdgeS005G021082P02AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (284512988729452241516653734754819390520123260527581570212135620036719928839683908040820485120503727187894409782273251402167301411163723617983624792439785292227407442818892837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (284512988729452241516653734754819390520123260527581570212135620036719928839683908040820485120503727187894409782273251402167301411163723617983624792439785292227407442818892837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G021082P02AtanShifted.hi = q11EdgeS005G021082P02AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G021082P02AtanValue_exact : atanI q11EdgeS005G021082P02AtanArgument = q11EdgeS005G021082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G021082P02AtanArgument q11EdgeS005G021082P02AtanMagnitude q11EdgeS005G021082P02AtanPositive q11EdgeS005G021082P02AtanValue
    q11EdgeS005G021082P02AtanMagnitude_exact q11EdgeS005G021082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P02AtanArgument = N3.frac (-4115476695771592483339) (23459739352850000000000) := by simp only [q11EdgeS005G021082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-4115476695771592483339 : Int) * 1 < (0 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G021082P02AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082P02AtanPositive.lo = N3.frac (284512988727961869039435093902855374910301908498223992500440394846655635290118273082172450688022381915636634517760391320097649079671374612938560245464792645997479138948021211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec9bddc94a02aea3
  have hBridge10 : q11EdgeS005G021082P02AtanPositive.hi = N3.frac (284512988729452241516653734754819390520123260527581570212135620036719928839683908040820485120503727187894409782273251402167301411163723617983624792439785292227407442818892837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b71c1cbc809229f6
  have hBridge11 : (-q11EdgeS005G021082P02AtanPositive.hi) = N3.frac (-284512988729452241516653734754819390520123260527581570212135620036719928839683908040820485120503727187894409782273251402167301411163723617983624792439785292227407442818892837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (284512988729452241516653734754819390520123260527581570212135620036719928839683908040820485120503727187894409782273251402167301411163723617983624792439785292227407442818892837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-190941359569 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (-284512988729452241516653734754819390520123260527581570212135620036719928839683908040820485120503727187894409782273251402167301411163723617983624792439785292227407442818892837 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1243623919889433680798424185692955388944239348996690414190558147768280134728318860981778154954648637339833178078627521261647088470927555505255524848740873785821494824023359488 rfl
  have hInt14 : (-284512988729452241516653734754819390520123260527581570212135620036719928839683908040820485120503727187894409782273251402167301411163723617983624792439785292227407442818892837 : Int) * 1099511627776 < ((-190941359569 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 394708079362585325143177257569257986740189995047863512945829181963834830372220753737298526254466393314185607327216294278466148430288083717935403209741814214178505175976640511 rfl
  have hBridge15 : (rdn (-q11EdgeS005G021082P02AtanPositive.hi)) = N3.frac (-190941359569) 1099511627776 := root129_rdn_cert (-190941359569 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G021082P02AtanPositive.lo) = N3.frac (-284512988727961869039435093902855374910301908498223992500440394846655635290118273082172450688022381915636634517760391320097649079671374612938560245464792645997479138948021211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (284512988727961869039435093902855374910301908498223992500440394846655635290118273082172450688022381915636634517760391320097649079671374612938560245464792645997479138948021211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-190941359567 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (-284512988727961869039435093902855374910301908498223992500440394846655635290118273082172450688022381915636634517760391320097649079671374612938560245464792645997479138948021211 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1243973789056631955050108992162890075619881214298570768188641200814573400761890033383161780799961982442738149194520091731080053396704872561526778012156364742658318039215243263 rfl
  have hInt19 : (-284512988727961869039435093902855374910301908498223992500440394846655635290118273082172450688022381915636634517760391320097649079671374612938560245464792645997479138948021211 : Int) * 1099511627776 ≤ (-190941359567 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 394358210195387050891492451099323300064548129745983158947746128917541564338649581335914900409153048211280636211323723809033183504510766661664150046326323257341681960784756736 rfl
  have hBridge20 : (rup (-q11EdgeS005G021082P02AtanPositive.lo)) = N3.frac (-190941359567) 1099511627776 := root129_rup_cert (-190941359567 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G021082P02AtanValue.lo = N3.frac (-190941359569) (1099511627776) := by simp only [q11EdgeS005G021082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G021082P02AtanValue.hi = N3.frac (-190941359567) (1099511627776) := by simp only [q11EdgeS005G021082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-190941359569 : Int) * 1099511627776 = (-190941359569 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G021082P02AtanPositive.hi)) = q11EdgeS005G021082P02AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-190941359567 : Int) * 1099511627776 = (-190941359567 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G021082P02AtanPositive.lo)) = q11EdgeS005G021082P02AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G021082P02 : EV := ⟨⟨((8473028585 : Rat) / 549755813888), ((16946057173 : Rat) / 1099511627776)⟩, ⟨((-191881686401 : Rat) / 2199023255552), ((-191881686399 : Rat) / 2199023255552)⟩, ⟨((-190941359569 : Rat) / 1099511627776), ((-190941359567 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G021082P02AtU_exact : edge q11EdgeS005G021082P02U q11EdgeS005G021082Y = q11EdgeS005G021082P02 := by
  refine q11Edge082_exact q11EdgeS005G021082P02U q11EdgeS005G021082Y q11EdgeS005G021082P02LogArgument q11EdgeS005G021082P02AtanArgument q11EdgeS005G021082P02LogValue q11EdgeS005G021082P02AtanValue q11EdgeS005G021082P02
    q11EdgeS005G021082P02LogArgument_exact q11EdgeS005G021082P02AtanArgument_exact q11EdgeS005G021082P02LogValue_exact q11EdgeS005G021082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P02U = N3.frac (-4115476695771592483339) (25989659636683470445000) := by simp only [q11EdgeS005G021082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-4115476695771592483339 : Int) * 1 < (0 : Int) * 25989659636683470445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G021082P02U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (5197931927336694089 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 5197931927336694089 ≤ (4691947870570000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G021082P02LogValue.lo = N3.frac (-191881686401) (1099511627776) := by simp only [q11EdgeS005G021082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G021082P02LogValue.hi = N3.frac (-191881686399) (1099511627776) := by simp only [q11EdgeS005G021082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-191881686401 : Int) * (2199023255552 : Int) = (-191881686401 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P02LogValue.lo) = N3.frac (-191881686401) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-191881686399 : Int) * (2199023255552 : Int) = (-191881686399 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P02LogValue.hi) = N3.frac (-191881686399) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G021082P02AtanValue.lo = N3.frac (-190941359569) (1099511627776) := by simp only [q11EdgeS005G021082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G021082P02AtanValue.hi = N3.frac (-190941359567) (1099511627776) := by simp only [q11EdgeS005G021082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-191881686399 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2390904941951 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P02LogValue.hi) - (1 : Rat)) = N3.frac (-2390904941951) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (57151865944948094702109474160640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-4115476695771592483339 : Int) * (-2390904941951 : Int) * (57151865944948094702109474160640000 : Int) = (9839713570404472613532459729654389 : Int) * 25989659636683470445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P02LogValue.hi) - (1 : Rat))) = N3.frac (9839713570404472613532459729654389) (57151865944948094702109474160640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (4691947870570000000 : Int) * (-190941359569 : Int) * (44649895269490698986023026688 : Int) = (-6999116448699298773315078125 : Int) * 5197931927336694089 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G021082Y * q11EdgeS005G021082P02AtanValue.lo) = N3.frac (-6999116448699298773315078125) (44649895269490698986023026688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (57151865944948094702109474160640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (57151865944948094702109474160640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((9839713570404472613532459729654389 : Int) * 44649895269490698986023026688 + (-6999116448699298773315078125 : Int) * 57151865944948094702109474160640000) * (57151865944948094702109474160640000 : Int) = (880844516069370183689159729654389 : Int) * 57151865944948094702109474160640000 * 44649895269490698986023026688 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P02AtanValue.lo)) = N3.frac (880844516069370183689159729654389) (57151865944948094702109474160640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-191881686401 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2390904941953 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P02LogValue.lo) - (1 : Rat)) = N3.frac (-2390904941953) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (57151865944948094702109474160640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-4115476695771592483339 : Int) * (-2390904941953 : Int) * (57151865944948094702109474160640000 : Int) = (9839713570412703566924002914621067 : Int) * 25989659636683470445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P02LogValue.lo) - (1 : Rat))) = N3.frac (9839713570412703566924002914621067) (57151865944948094702109474160640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (4691947870570000000 : Int) * (-190941359567 : Int) * (44649895269490698986023026688 : Int) = (-6999116448625987087837421875 : Int) * 5197931927336694089 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G021082Y * q11EdgeS005G021082P02AtanValue.hi) = N3.frac (-6999116448625987087837421875) (44649895269490698986023026688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (57151865944948094702109474160640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (57151865944948094702109474160640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((9839713570412703566924002914621067 : Int) * 44649895269490698986023026688 + (-6999116448625987087837421875 : Int) * 57151865944948094702109474160640000) * (57151865944948094702109474160640000 : Int) = (880844516171440094492102914621067 : Int) * 57151865944948094702109474160640000 * 44649895269490698986023026688 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P02AtanValue.hi)) = N3.frac (880844516171440094492102914621067) (57151865944948094702109474160640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (57151865944948094702109474160640000 : Nat) := by decide +kernel
  have hInt79 : (16946057170 : Int) * 57151865944948094702109474160640000 ≤ (880844516069370183689159729654389 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (880844516069370183689159729654389 : Int) * 1099511627776 < ((16946057170 : Int)+1) * 57151865944948094702109474160640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P02AtanValue.lo))) = N3.frac (16946057170) 1099511627776 := root129_rdn_cert (16946057170 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (57151865944948094702109474160640000 : Nat) := by decide +kernel
  have hInt83 : ((16946057173 : Int)-1) * 57151865944948094702109474160640000 < (880844516171440094492102914621067 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (880844516171440094492102914621067 : Int) * 1099511627776 ≤ (16946057173 : Int) * 57151865944948094702109474160640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P02AtanValue.hi))) = N3.frac (16946057173) 1099511627776 := root129_rup_cert (16946057173 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G021082P02.g.lo = N3.frac (8473028585) (549755813888) := by simp only [q11EdgeS005G021082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (16946057170 : Int) * 549755813888 = (8473028585 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P02AtanValue.lo))) = q11EdgeS005G021082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G021082P02.g.hi = N3.frac (16946057173) (1099511627776) := by simp only [q11EdgeS005G021082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (16946057173 : Int) * 1099511627776 = (16946057173 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P02AtanValue.hi))) = q11EdgeS005G021082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G021082P02.l.lo = N3.frac (-191881686401) (2199023255552) := by simp only [q11EdgeS005G021082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-191881686401 : Int) * 2199023255552 = (-191881686401 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P02LogValue.lo) = q11EdgeS005G021082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G021082P02.l.hi = N3.frac (-191881686399) (2199023255552) := by simp only [q11EdgeS005G021082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-191881686399 : Int) * 2199023255552 = (-191881686399 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P02LogValue.hi) = q11EdgeS005G021082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G021082P02.a.lo = N3.frac (-190941359569) (1099511627776) := by simp only [q11EdgeS005G021082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-190941359569 : Int) * 1099511627776 = (-190941359569 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G021082P02AtanValue.lo = q11EdgeS005G021082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G021082P02.a.hi = N3.frac (-190941359567) (1099511627776) := by simp only [q11EdgeS005G021082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-190941359567 : Int) * 1099511627776 = (-190941359567 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G021082P02AtanValue.hi = q11EdgeS005G021082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G021082P02_exact : edge (q11EdgeS005G021082X - pinnedEdge 2) q11EdgeS005G021082Y = q11EdgeS005G021082P02 := by
  rw [q11EdgeS005G021082P02U_exact]
  exact q11EdgeS005G021082P02AtU_exact

end Li2Lean.P0.Q11Data
end
