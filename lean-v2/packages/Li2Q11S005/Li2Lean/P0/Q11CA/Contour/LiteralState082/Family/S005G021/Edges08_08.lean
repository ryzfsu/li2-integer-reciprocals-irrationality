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

def q11EdgeS005G021082P08U : Rat := ((-23607721423284195317089 : Rat) / 25989659636683470445000)
def q11EdgeS005G021082P08LogArgument : Rat := ((1107683881303050489483319793573549317255433921 : Rat) / 675462408030653980970098047889188498025000000)
def q11EdgeS005G021082P08AtanArgument : Rat := ((-23607721423284195317089 : Rat) / 23459739352850000000000)
theorem q11EdgeS005G021082P08U_exact : q11EdgeS005G021082X - pinnedEdge 8 = q11EdgeS005G021082P08U := by
  have hBridge1 : q11EdgeS005G021082X = N3.frac (8879353122570142739161) (25989659636683470445000) := by simp only [q11EdgeS005G021082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((8879353122570142739161 : Int) * 32 - (40 : Int) * 25989659636683470445000) * (25989659636683470445000 : Int) = (-23607721423284195317089 : Int) * 25989659636683470445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G021082X - pinnedEdge 8) = N3.frac (-23607721423284195317089) (25989659636683470445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G021082P08U = N3.frac (-23607721423284195317089) (25989659636683470445000) := by simp only [q11EdgeS005G021082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-23607721423284195317089 : Int) * 25989659636683470445000 = (-23607721423284195317089 : Int) * 25989659636683470445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G021082X - pinnedEdge 8) = q11EdgeS005G021082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G021082P08LogArgument_exact : q11EdgeS005G021082P08U ^ 2 + q11EdgeS005G021082Y ^ 2 = q11EdgeS005G021082P08LogArgument := by
  have hBridge1 : q11EdgeS005G021082P08U = N3.frac (-23607721423284195317089) (25989659636683470445000) := by simp only [q11EdgeS005G021082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-23607721423284195317089 : Int) * (-23607721423284195317089 : Int) * (675462408030653980970098047889188498025000000 : Int) = (557324510799391552680197293573549317255433921 : Int) * 25989659636683470445000 * 25989659636683470445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P08U * q11EdgeS005G021082P08U) = N3.frac (557324510799391552680197293573549317255433921) (675462408030653980970098047889188498025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P08U ^ 2) = (q11EdgeS005G021082P08U * q11EdgeS005G021082P08U) := pow_two q11EdgeS005G021082P08U
  have hBridge8 : (q11EdgeS005G021082P08U ^ 2) = N3.frac (557324510799391552680197293573549317255433921) (675462408030653980970098047889188498025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((557324510799391552680197293573549317255433921 : Int) * 27018496321226159238803921915567539921 + (22014374820146357472124900000000000000 : Int) * 675462408030653980970098047889188498025000000) * (675462408030653980970098047889188498025000000 : Int) = (1107683881303050489483319793573549317255433921 : Int) * 675462408030653980970098047889188498025000000 * 27018496321226159238803921915567539921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G021082P08U ^ 2) + (q11EdgeS005G021082Y ^ 2)) = N3.frac (1107683881303050489483319793573549317255433921) (675462408030653980970098047889188498025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G021082P08LogArgument = N3.frac (1107683881303050489483319793573549317255433921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1107683881303050489483319793573549317255433921 : Int) * 675462408030653980970098047889188498025000000 = (1107683881303050489483319793573549317255433921 : Int) * 675462408030653980970098047889188498025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G021082P08U ^ 2) + (q11EdgeS005G021082Y ^ 2)) = q11EdgeS005G021082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G021082P08AtanArgument_exact : q11EdgeS005G021082P08U / q11EdgeS005G021082Y = q11EdgeS005G021082P08AtanArgument := by
  have hBridge1 : q11EdgeS005G021082P08U = N3.frac (-23607721423284195317089) (25989659636683470445000) := by simp only [q11EdgeS005G021082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082Y = N3.frac (4691947870570000000) (5197931927336694089) := by simp only [q11EdgeS005G021082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4691947870570000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-23607721423284195317089 : Int) * 5197931927336694089 * (23459739352850000000000 : Int) = (-23607721423284195317089 : Int) * 25989659636683470445000 * (4691947870570000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P08U / q11EdgeS005G021082Y) = N3.frac (-23607721423284195317089) (23459739352850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G021082P08AtanArgument = N3.frac (-23607721423284195317089) (23459739352850000000000) := by simp only [q11EdgeS005G021082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-23607721423284195317089 : Int) * 23459739352850000000000 = (-23607721423284195317089 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G021082P08U / q11EdgeS005G021082Y) = q11EdgeS005G021082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G021082P08LogK : Int := 1
def q11EdgeS005G021082P08LogDown : Rat := ((450769462857 : Rat) / 549755813888)
def q11EdgeS005G021082P08LogUp : Rat := ((901538925715 : Rat) / 1099511627776)
def q11EdgeS005G021082P08LogY : Rat := ((-98986351031 : Rat) / 1000525276745)
theorem q11EdgeS005G021082P08LogK_exact : logRed q11EdgeS005G021082P08LogArgument = q11EdgeS005G021082P08LogK := by
  have hBridge1 : q11EdgeS005G021082P08LogArgument = N3.frac (1107683881303050489483319793573549317255433921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (675462408030653980970098047889188498025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-218230200910367408503764525409705573686395519 : Int) * 1107683881303050489483319793573549317255433921 + (357873470215340284114831694643331997046127871 : Int) * 675462408030653980970098047889188498025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G021082P08LogArgument.num = (1107683881303050489483319793573549317255433921 : Int) ∧ q11EdgeS005G021082P08LogArgument.den = (675462408030653980970098047889188498025000000 : Nat) := N3.canonical hInt2 (-218230200910367408503764525409705573686395519) (357873470215340284114831694643331997046127871) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1107683881303050489483319793573549317255433921 := by decide +kernel
  have hInt6 : (1107683881303050489483319793573549317255433921 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1107683881303050489483319793573549317255433921 = 149 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1107683881303050489483319793573549317255433921 : Int) * 1 * (1350924816061307961940196095778376996050000000 : Int) = (1107683881303050489483319793573549317255433921 : Int) * 675462408030653980970098047889188498025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082P08LogArgument / pow2z (1 : Int)) = N3.frac (1107683881303050489483319793573549317255433921) (1350924816061307961940196095778376996050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (1107683881303050489483319793573549317255433921 : Int) * 3 ≤ (4 : Int) * 1350924816061307961940196095778376996050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G021082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1350924816061307961940196095778376996050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1350924816061307961940196095778376996050000000 ≤ (1107683881303050489483319793573549317255433921 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G021082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 148 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G021082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G021082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1107683881303050489483319793573549317255433921 : Int) - (Nat.log2 675462408030653980970098047889188498025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G021082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G021082P08LogDown_exact : rdn (q11EdgeS005G021082P08LogArgument / pow2z q11EdgeS005G021082P08LogK) = q11EdgeS005G021082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G021082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G021082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G021082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P08LogArgument = N3.frac (1107683881303050489483319793573549317255433921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1350924816061307961940196095778376996050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1107683881303050489483319793573549317255433921 : Int) * 1 * (1350924816061307961940196095778376996050000000 : Int) = (1107683881303050489483319793573549317255433921 : Int) * 675462408030653980970098047889188498025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P08LogArgument / pow2z q11EdgeS005G021082P08LogK) = N3.frac (1107683881303050489483319793573549317255433921) (1350924816061307961940196095778376996050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1350924816061307961940196095778376996050000000 : Nat) := by decide +kernel
  have hInt17 : (901538925714 : Int) * 1350924816061307961940196095778376996050000000 ≤ (1107683881303050489483319793573549317255433921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1107683881303050489483319793573549317255433921 : Int) * 1099511627776 < ((901538925714 : Int)+1) * 1350924816061307961940196095778376996050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G021082P08LogArgument / pow2z q11EdgeS005G021082P08LogK)) = N3.frac (901538925714) 1099511627776 := root129_rdn_cert (901538925714 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G021082P08LogDown = N3.frac (450769462857) (549755813888) := by simp only [q11EdgeS005G021082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (901538925714 : Int) * 549755813888 = (450769462857 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G021082P08LogArgument / pow2z q11EdgeS005G021082P08LogK)) = q11EdgeS005G021082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G021082P08LogUp_exact : rup (q11EdgeS005G021082P08LogArgument / pow2z q11EdgeS005G021082P08LogK) = q11EdgeS005G021082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G021082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G021082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G021082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P08LogArgument = N3.frac (1107683881303050489483319793573549317255433921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1350924816061307961940196095778376996050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1107683881303050489483319793573549317255433921 : Int) * 1 * (1350924816061307961940196095778376996050000000 : Int) = (1107683881303050489483319793573549317255433921 : Int) * 675462408030653980970098047889188498025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P08LogArgument / pow2z q11EdgeS005G021082P08LogK) = N3.frac (1107683881303050489483319793573549317255433921) (1350924816061307961940196095778376996050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1350924816061307961940196095778376996050000000 : Nat) := by decide +kernel
  have hInt17 : ((901538925715 : Int)-1) * 1350924816061307961940196095778376996050000000 < (1107683881303050489483319793573549317255433921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1107683881303050489483319793573549317255433921 : Int) * 1099511627776 ≤ (901538925715 : Int) * 1350924816061307961940196095778376996050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G021082P08LogArgument / pow2z q11EdgeS005G021082P08LogK)) = N3.frac (901538925715) 1099511627776 := root129_rup_cert (901538925715 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G021082P08LogUp = N3.frac (901538925715) (1099511627776) := by simp only [q11EdgeS005G021082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (901538925715 : Int) * 1099511627776 = (901538925715 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G021082P08LogArgument / pow2z q11EdgeS005G021082P08LogK)) = q11EdgeS005G021082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G021082P08LogY_exact : logCoordinate q11EdgeS005G021082P08LogDown = q11EdgeS005G021082P08LogY := by
  have hBridge1 : q11EdgeS005G021082P08LogDown = N3.frac (450769462857) (549755813888) := by simp only [q11EdgeS005G021082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((450769462857 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-98986351031 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G021082P08LogDown - (1 : Rat)) = N3.frac (-98986351031) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((450769462857 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1000525276745 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G021082P08LogDown + (1 : Rat)) = N3.frac (1000525276745) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1000525276745 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1000525276745 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-98986351031 : Int) * 549755813888 * (1000525276745 : Int) = (-98986351031 : Int) * 549755813888 * (1000525276745 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G021082P08LogDown - (1 : Rat)) / (q11EdgeS005G021082P08LogDown + (1 : Rat))) = N3.frac (-98986351031) (1000525276745) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G021082P08LogDown = ((q11EdgeS005G021082P08LogDown - (1 : Rat)) / (q11EdgeS005G021082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G021082P08LogDown = N3.frac (-98986351031) (1000525276745) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G021082P08LogY = N3.frac (-98986351031) (1000525276745) := by simp only [q11EdgeS005G021082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1000525276745 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1000525276745 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-98986351031 : Int) * 1000525276745 = (-98986351031 : Int) * 1000525276745 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G021082P08LogDown = q11EdgeS005G021082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G021082P08LogH0 : Rat := ((698935162481128652949202889924566305578054978425362660891539598076828870933837568362075154077066677162495618670124015299388 : Rat) / 696648784336308665875035822769902200531449679007052394660577434561387446604377943871517412758860132015043296988161064453125)
def q11EdgeS005G021082P08LogH1 : Rat := ((233344425435506389520568654046470254952124337605393093192842627980902494132852283922808460389640583 : Rat) / 695917493769942808919140580285960308647026906294378406596763673752217604968002962759061964958203125)
def q11EdgeS005G021082P08LogH2 : Rat := ((140016924932965870775172038543134214476704360216902794020269170937563855328 : Rat) / 695186970858533768089436204733182531407669576613305767748527734484263953125)
def q11EdgeS005G021082P08LogH3 : Rat := ((99969483700785056965952533755236712510121967340623 : Rat) / 694457214796253928717157874567533659558912922183125)
def q11EdgeS005G021082P08LogH4 : Rat := ((11099743802676138408611924 : Rat) / 99104032111160224941707475)
def q11EdgeS005G021082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G021082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G021082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G021082P08LogP1 : Rat := ((9798297690432354762961 : Rat) / 1001050829405658837795025)
def q11EdgeS005G021082P08LogP2 : Rat := ((96006637630332017450549458361235062497487521 : Rat) / 1002102763053757472896331709332660403403914750625)
def q11EdgeS005G021082P08LogP3 : Rat := ((940701615759458207574103269240201925025116332775429727800010509681 : Rat) / 1003155802104666332019388462818445211266478465531465754326879847740640625)
def q11EdgeS005G021082P08LogP4 : Rat := ((9217274469081883775023586822147205930921633221280774456688742274190951232816437550725441 : Rat) / 1004209947719975193245513102865743591121250947033735074454204435428885432854261129522455937890625)
def q11EdgeS005G021082P08LogP5 : Rat := ((90313599142486130731888465437809083445577196848414747272038140575258708810323001035617807956199647457147190801 : Rat) / 1005265201062494467352144044401013276380158266965443570938784176856258941709059082065681692292727463225170702724619140625)
def q11EdgeS005G021082P08LogP6 : Rat := ((884919529892455350356705124153745275904070275956782696444768308695871449340337684430099698842695321735272812062154189774053394721761 : Rat) / 1006321563296256480489570866994762035175193278514810753548262892864396589799635479581524655247054427359552419333901217276256897912517285400390625)
theorem q11EdgeS005G021082P08LogH6_exact : hsum (q11EdgeS005G021082P08LogY ^ 2) 6 0 = q11EdgeS005G021082P08LogH6 := by
  have hBridge1 : q11EdgeS005G021082P08LogY = N3.frac (-98986351031) (1000525276745) := by simp only [q11EdgeS005G021082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1000525276745 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1000525276745 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1001050829405658837795025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-98986351031 : Int) * (-98986351031 : Int) * (1001050829405658837795025 : Int) = (9798297690432354762961 : Int) * 1000525276745 * 1000525276745 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P08LogY * q11EdgeS005G021082P08LogY) = N3.frac (9798297690432354762961) (1001050829405658837795025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P08LogY ^ 2) = (q11EdgeS005G021082P08LogY * q11EdgeS005G021082P08LogY) := pow_two q11EdgeS005G021082P08LogY
  have hBridge8 : (q11EdgeS005G021082P08LogY ^ 2) = N3.frac (9798297690432354762961) (1001050829405658837795025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G021082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G021082P08LogH5_exact : hsum (q11EdgeS005G021082P08LogY ^ 2) 5 1 = q11EdgeS005G021082P08LogH5 := by
  have hBridge1 : q11EdgeS005G021082P08LogY = N3.frac (-98986351031) (1000525276745) := by simp only [q11EdgeS005G021082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1000525276745 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1000525276745 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1001050829405658837795025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-98986351031 : Int) * (-98986351031 : Int) * (1001050829405658837795025 : Int) = (9798297690432354762961 : Int) * 1000525276745 * 1000525276745 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P08LogY * q11EdgeS005G021082P08LogY) = N3.frac (9798297690432354762961) (1001050829405658837795025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P08LogY ^ 2) = (q11EdgeS005G021082P08LogY * q11EdgeS005G021082P08LogY) := pow_two q11EdgeS005G021082P08LogY
  have hBridge8 : (q11EdgeS005G021082P08LogY ^ 2) = N3.frac (9798297690432354762961) (1001050829405658837795025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1001050829405658837795025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9798297690432354762961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1001050829405658837795025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P08LogY ^ 2) * q11EdgeS005G021082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G021082P08LogY ^ 2) * q11EdgeS005G021082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G021082P08LogY ^ 2) * q11EdgeS005G021082P08LogH6)) = q11EdgeS005G021082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P08LogY ^ 2) 5 0 q11EdgeS005G021082P08LogH6 q11EdgeS005G021082P08LogH5 q11EdgeS005G021082P08LogH6_exact hBridge32
theorem q11EdgeS005G021082P08LogH4_exact : hsum (q11EdgeS005G021082P08LogY ^ 2) 4 2 = q11EdgeS005G021082P08LogH4 := by
  have hBridge1 : q11EdgeS005G021082P08LogY = N3.frac (-98986351031) (1000525276745) := by simp only [q11EdgeS005G021082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1000525276745 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1000525276745 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1001050829405658837795025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-98986351031 : Int) * (-98986351031 : Int) * (1001050829405658837795025 : Int) = (9798297690432354762961 : Int) * 1000525276745 * 1000525276745 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P08LogY * q11EdgeS005G021082P08LogY) = N3.frac (9798297690432354762961) (1001050829405658837795025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P08LogY ^ 2) = (q11EdgeS005G021082P08LogY * q11EdgeS005G021082P08LogY) := pow_two q11EdgeS005G021082P08LogY
  have hBridge8 : (q11EdgeS005G021082P08LogY ^ 2) = N3.frac (9798297690432354762961) (1001050829405658837795025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P08LogH4 = N3.frac (11099743802676138408611924) (99104032111160224941707475) := by simp only [q11EdgeS005G021082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1001050829405658837795025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11011559123462247215745275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9798297690432354762961 : Int) * (1 : Int) * (11011559123462247215745275 : Int) = (9798297690432354762961 : Int) * 1001050829405658837795025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P08LogY ^ 2) * q11EdgeS005G021082P08LogH5) = N3.frac (9798297690432354762961) (11011559123462247215745275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11011559123462247215745275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (99104032111160224941707475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11011559123462247215745275 + (9798297690432354762961 : Int) * 9) * (99104032111160224941707475 : Int) = (11099743802676138408611924 : Int) * 9 * 11011559123462247215745275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G021082P08LogY ^ 2) * q11EdgeS005G021082P08LogH5)) = N3.frac (11099743802676138408611924) (99104032111160224941707475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99104032111160224941707475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (99104032111160224941707475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11099743802676138408611924 : Int) * 99104032111160224941707475 = (11099743802676138408611924 : Int) * 99104032111160224941707475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G021082P08LogY ^ 2) * q11EdgeS005G021082P08LogH5)) = q11EdgeS005G021082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P08LogY ^ 2) 4 1 q11EdgeS005G021082P08LogH5 q11EdgeS005G021082P08LogH4 q11EdgeS005G021082P08LogH5_exact hBridge32
theorem q11EdgeS005G021082P08LogH3_exact : hsum (q11EdgeS005G021082P08LogY ^ 2) 3 3 = q11EdgeS005G021082P08LogH3 := by
  have hBridge1 : q11EdgeS005G021082P08LogY = N3.frac (-98986351031) (1000525276745) := by simp only [q11EdgeS005G021082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1000525276745 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1000525276745 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1001050829405658837795025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-98986351031 : Int) * (-98986351031 : Int) * (1001050829405658837795025 : Int) = (9798297690432354762961 : Int) * 1000525276745 * 1000525276745 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P08LogY * q11EdgeS005G021082P08LogY) = N3.frac (9798297690432354762961) (1001050829405658837795025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P08LogY ^ 2) = (q11EdgeS005G021082P08LogY * q11EdgeS005G021082P08LogY) := pow_two q11EdgeS005G021082P08LogY
  have hBridge8 : (q11EdgeS005G021082P08LogY ^ 2) = N3.frac (9798297690432354762961) (1001050829405658837795025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P08LogH3 = N3.frac (99969483700785056965952533755236712510121967340623) (694457214796253928717157874567533659558912922183125) := by simp only [q11EdgeS005G021082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P08LogH4 = N3.frac (11099743802676138408611924) (99104032111160224941707475) := by simp only [q11EdgeS005G021082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1001050829405658837795025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (99104032111160224941707475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (99208173542321989816736839223933379936987560311875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9798297690432354762961 : Int) * (11099743802676138408611924 : Int) * (99208173542321989816736839223933379936987560311875 : Int) = (108758594066152449887956361614761796162058146964 : Int) * 1001050829405658837795025 * 99104032111160224941707475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P08LogY ^ 2) * q11EdgeS005G021082P08LogH4) = N3.frac (108758594066152449887956361614761796162058146964) (99208173542321989816736839223933379936987560311875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (99208173542321989816736839223933379936987560311875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (694457214796253928717157874567533659558912922183125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 99208173542321989816736839223933379936987560311875 + (108758594066152449887956361614761796162058146964 : Int) * 7) * (694457214796253928717157874567533659558912922183125 : Int) = (99969483700785056965952533755236712510121967340623 : Int) * 7 * 99208173542321989816736839223933379936987560311875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G021082P08LogY ^ 2) * q11EdgeS005G021082P08LogH4)) = N3.frac (99969483700785056965952533755236712510121967340623) (694457214796253928717157874567533659558912922183125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (694457214796253928717157874567533659558912922183125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (694457214796253928717157874567533659558912922183125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (99969483700785056965952533755236712510121967340623 : Int) * 694457214796253928717157874567533659558912922183125 = (99969483700785056965952533755236712510121967340623 : Int) * 694457214796253928717157874567533659558912922183125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G021082P08LogY ^ 2) * q11EdgeS005G021082P08LogH4)) = q11EdgeS005G021082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P08LogY ^ 2) 3 2 q11EdgeS005G021082P08LogH4 q11EdgeS005G021082P08LogH3 q11EdgeS005G021082P08LogH4_exact hBridge32
theorem q11EdgeS005G021082P08LogH2_exact : hsum (q11EdgeS005G021082P08LogY ^ 2) 2 4 = q11EdgeS005G021082P08LogH2 := by
  have hBridge1 : q11EdgeS005G021082P08LogY = N3.frac (-98986351031) (1000525276745) := by simp only [q11EdgeS005G021082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1000525276745 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1000525276745 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1001050829405658837795025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-98986351031 : Int) * (-98986351031 : Int) * (1001050829405658837795025 : Int) = (9798297690432354762961 : Int) * 1000525276745 * 1000525276745 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P08LogY * q11EdgeS005G021082P08LogY) = N3.frac (9798297690432354762961) (1001050829405658837795025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P08LogY ^ 2) = (q11EdgeS005G021082P08LogY * q11EdgeS005G021082P08LogY) := pow_two q11EdgeS005G021082P08LogY
  have hBridge8 : (q11EdgeS005G021082P08LogY ^ 2) = N3.frac (9798297690432354762961) (1001050829405658837795025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P08LogH2 = N3.frac (140016924932965870775172038543134214476704360216902794020269170937563855328) (695186970858533768089436204733182531407669576613305767748527734484263953125) := by simp only [q11EdgeS005G021082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P08LogH3 = N3.frac (99969483700785056965952533755236712510121967340623) (694457214796253928717157874567533659558912922183125) := by simp only [q11EdgeS005G021082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1001050829405658837795025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (694457214796253928717157874567533659558912922183125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (695186970858533768089436204733182531407669576613305767748527734484263953125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9798297690432354762961 : Int) * (99969483700785056965952533755236712510121967340623 : Int) * (695186970858533768089436204733182531407669576613305767748527734484263953125 : Int) = (979530761259117157284797596497708195170444894241640470563624040711064703 : Int) * 1001050829405658837795025 * 694457214796253928717157874567533659558912922183125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P08LogY ^ 2) * q11EdgeS005G021082P08LogH3) = N3.frac (979530761259117157284797596497708195170444894241640470563624040711064703) (695186970858533768089436204733182531407669576613305767748527734484263953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (695186970858533768089436204733182531407669576613305767748527734484263953125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (695186970858533768089436204733182531407669576613305767748527734484263953125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 695186970858533768089436204733182531407669576613305767748527734484263953125 + (979530761259117157284797596497708195170444894241640470563624040711064703 : Int) * 5) * (695186970858533768089436204733182531407669576613305767748527734484263953125 : Int) = (140016924932965870775172038543134214476704360216902794020269170937563855328 : Int) * 5 * 695186970858533768089436204733182531407669576613305767748527734484263953125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G021082P08LogY ^ 2) * q11EdgeS005G021082P08LogH3)) = N3.frac (140016924932965870775172038543134214476704360216902794020269170937563855328) (695186970858533768089436204733182531407669576613305767748527734484263953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (695186970858533768089436204733182531407669576613305767748527734484263953125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (695186970858533768089436204733182531407669576613305767748527734484263953125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (140016924932965870775172038543134214476704360216902794020269170937563855328 : Int) * 695186970858533768089436204733182531407669576613305767748527734484263953125 = (140016924932965870775172038543134214476704360216902794020269170937563855328 : Int) * 695186970858533768089436204733182531407669576613305767748527734484263953125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G021082P08LogY ^ 2) * q11EdgeS005G021082P08LogH3)) = q11EdgeS005G021082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P08LogY ^ 2) 2 3 q11EdgeS005G021082P08LogH3 q11EdgeS005G021082P08LogH2 q11EdgeS005G021082P08LogH3_exact hBridge32
theorem q11EdgeS005G021082P08LogH1_exact : hsum (q11EdgeS005G021082P08LogY ^ 2) 1 5 = q11EdgeS005G021082P08LogH1 := by
  have hBridge1 : q11EdgeS005G021082P08LogY = N3.frac (-98986351031) (1000525276745) := by simp only [q11EdgeS005G021082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1000525276745 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1000525276745 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1001050829405658837795025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-98986351031 : Int) * (-98986351031 : Int) * (1001050829405658837795025 : Int) = (9798297690432354762961 : Int) * 1000525276745 * 1000525276745 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P08LogY * q11EdgeS005G021082P08LogY) = N3.frac (9798297690432354762961) (1001050829405658837795025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P08LogY ^ 2) = (q11EdgeS005G021082P08LogY * q11EdgeS005G021082P08LogY) := pow_two q11EdgeS005G021082P08LogY
  have hBridge8 : (q11EdgeS005G021082P08LogY ^ 2) = N3.frac (9798297690432354762961) (1001050829405658837795025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P08LogH1 = N3.frac (233344425435506389520568654046470254952124337605393093192842627980902494132852283922808460389640583) (695917493769942808919140580285960308647026906294378406596763673752217604968002962759061964958203125) := by simp only [q11EdgeS005G021082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P08LogH2 = N3.frac (140016924932965870775172038543134214476704360216902794020269170937563855328) (695186970858533768089436204733182531407669576613305767748527734484263953125) := by simp only [q11EdgeS005G021082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1001050829405658837795025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (695186970858533768089436204733182531407669576613305767748527734484263953125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (695917493769942808919140580285960308647026906294378406596763673752217604968002962759061964958203125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9798297690432354762961 : Int) * (140016924932965870775172038543134214476704360216902794020269170937563855328 : Int) * (695917493769942808919140580285960308647026906294378406596763673752217604968002962759061964958203125 : Int) = (1371927512192119880855127284483485403115368840600290993921403396829959143517963003121138736906208 : Int) * 1001050829405658837795025 * 695186970858533768089436204733182531407669576613305767748527734484263953125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P08LogY ^ 2) * q11EdgeS005G021082P08LogH2) = N3.frac (1371927512192119880855127284483485403115368840600290993921403396829959143517963003121138736906208) (695917493769942808919140580285960308647026906294378406596763673752217604968002962759061964958203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (695917493769942808919140580285960308647026906294378406596763673752217604968002962759061964958203125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (695917493769942808919140580285960308647026906294378406596763673752217604968002962759061964958203125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 695917493769942808919140580285960308647026906294378406596763673752217604968002962759061964958203125 + (1371927512192119880855127284483485403115368840600290993921403396829959143517963003121138736906208 : Int) * 3) * (695917493769942808919140580285960308647026906294378406596763673752217604968002962759061964958203125 : Int) = (233344425435506389520568654046470254952124337605393093192842627980902494132852283922808460389640583 : Int) * 3 * 695917493769942808919140580285960308647026906294378406596763673752217604968002962759061964958203125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G021082P08LogY ^ 2) * q11EdgeS005G021082P08LogH2)) = N3.frac (233344425435506389520568654046470254952124337605393093192842627980902494132852283922808460389640583) (695917493769942808919140580285960308647026906294378406596763673752217604968002962759061964958203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (695917493769942808919140580285960308647026906294378406596763673752217604968002962759061964958203125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (695917493769942808919140580285960308647026906294378406596763673752217604968002962759061964958203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (233344425435506389520568654046470254952124337605393093192842627980902494132852283922808460389640583 : Int) * 695917493769942808919140580285960308647026906294378406596763673752217604968002962759061964958203125 = (233344425435506389520568654046470254952124337605393093192842627980902494132852283922808460389640583 : Int) * 695917493769942808919140580285960308647026906294378406596763673752217604968002962759061964958203125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G021082P08LogY ^ 2) * q11EdgeS005G021082P08LogH2)) = q11EdgeS005G021082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P08LogY ^ 2) 1 4 q11EdgeS005G021082P08LogH2 q11EdgeS005G021082P08LogH1 q11EdgeS005G021082P08LogH2_exact hBridge32
theorem q11EdgeS005G021082P08LogH0_exact : hsum (q11EdgeS005G021082P08LogY ^ 2) 0 6 = q11EdgeS005G021082P08LogH0 := by
  have hBridge1 : q11EdgeS005G021082P08LogY = N3.frac (-98986351031) (1000525276745) := by simp only [q11EdgeS005G021082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1000525276745 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1000525276745 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1001050829405658837795025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-98986351031 : Int) * (-98986351031 : Int) * (1001050829405658837795025 : Int) = (9798297690432354762961 : Int) * 1000525276745 * 1000525276745 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P08LogY * q11EdgeS005G021082P08LogY) = N3.frac (9798297690432354762961) (1001050829405658837795025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P08LogY ^ 2) = (q11EdgeS005G021082P08LogY * q11EdgeS005G021082P08LogY) := pow_two q11EdgeS005G021082P08LogY
  have hBridge8 : (q11EdgeS005G021082P08LogY ^ 2) = N3.frac (9798297690432354762961) (1001050829405658837795025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P08LogH0 = N3.frac (698935162481128652949202889924566305578054978425362660891539598076828870933837568362075154077066677162495618670124015299388) (696648784336308665875035822769902200531449679007052394660577434561387446604377943871517412758860132015043296988161064453125) := by simp only [q11EdgeS005G021082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P08LogH1 = N3.frac (233344425435506389520568654046470254952124337605393093192842627980902494132852283922808460389640583) (695917493769942808919140580285960308647026906294378406596763673752217604968002962759061964958203125) := by simp only [q11EdgeS005G021082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1001050829405658837795025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (695917493769942808919140580285960308647026906294378406596763673752217604968002962759061964958203125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (696648784336308665875035822769902200531449679007052394660577434561387446604377943871517412758860132015043296988161064453125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9798297690432354762961 : Int) * (233344425435506389520568654046470254952124337605393093192842627980902494132852283922808460389640583 : Int) * (696648784336308665875035822769902200531449679007052394660577434561387446604377943871517412758860132015043296988161064453125 : Int) = (2286378144819987074167067154664105046605299418310266230962163515441424329459624490557741318206545147452321681962950846263 : Int) * 1001050829405658837795025 * 695917493769942808919140580285960308647026906294378406596763673752217604968002962759061964958203125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P08LogY ^ 2) * q11EdgeS005G021082P08LogH1) = N3.frac (2286378144819987074167067154664105046605299418310266230962163515441424329459624490557741318206545147452321681962950846263) (696648784336308665875035822769902200531449679007052394660577434561387446604377943871517412758860132015043296988161064453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (696648784336308665875035822769902200531449679007052394660577434561387446604377943871517412758860132015043296988161064453125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (696648784336308665875035822769902200531449679007052394660577434561387446604377943871517412758860132015043296988161064453125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 696648784336308665875035822769902200531449679007052394660577434561387446604377943871517412758860132015043296988161064453125 + (2286378144819987074167067154664105046605299418310266230962163515441424329459624490557741318206545147452321681962950846263 : Int) * 1) * (696648784336308665875035822769902200531449679007052394660577434561387446604377943871517412758860132015043296988161064453125 : Int) = (698935162481128652949202889924566305578054978425362660891539598076828870933837568362075154077066677162495618670124015299388 : Int) * 1 * 696648784336308665875035822769902200531449679007052394660577434561387446604377943871517412758860132015043296988161064453125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G021082P08LogY ^ 2) * q11EdgeS005G021082P08LogH1)) = N3.frac (698935162481128652949202889924566305578054978425362660891539598076828870933837568362075154077066677162495618670124015299388) (696648784336308665875035822769902200531449679007052394660577434561387446604377943871517412758860132015043296988161064453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (696648784336308665875035822769902200531449679007052394660577434561387446604377943871517412758860132015043296988161064453125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (696648784336308665875035822769902200531449679007052394660577434561387446604377943871517412758860132015043296988161064453125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (698935162481128652949202889924566305578054978425362660891539598076828870933837568362075154077066677162495618670124015299388 : Int) * 696648784336308665875035822769902200531449679007052394660577434561387446604377943871517412758860132015043296988161064453125 = (698935162481128652949202889924566305578054978425362660891539598076828870933837568362075154077066677162495618670124015299388 : Int) * 696648784336308665875035822769902200531449679007052394660577434561387446604377943871517412758860132015043296988161064453125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G021082P08LogY ^ 2) * q11EdgeS005G021082P08LogH1)) = q11EdgeS005G021082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P08LogY ^ 2) 0 5 q11EdgeS005G021082P08LogH1 q11EdgeS005G021082P08LogH0 q11EdgeS005G021082P08LogH1_exact hBridge32
theorem q11EdgeS005G021082P08LogP0_exact : (q11EdgeS005G021082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G021082P08LogP0 := by
  have hBridge1 : q11EdgeS005G021082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G021082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G021082P08LogP1_exact : (q11EdgeS005G021082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G021082P08LogP1 := by
  have hBridge1 : q11EdgeS005G021082P08LogP1 = N3.frac (9798297690432354762961) (1001050829405658837795025) := by simp only [q11EdgeS005G021082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P08LogY = N3.frac (-98986351031) (1000525276745) := by simp only [q11EdgeS005G021082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1000525276745 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1000525276745 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1001050829405658837795025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-98986351031 : Int) * (-98986351031 : Int) * (1001050829405658837795025 : Int) = (9798297690432354762961 : Int) * 1000525276745 * 1000525276745 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P08LogY * q11EdgeS005G021082P08LogY) = N3.frac (9798297690432354762961) (1001050829405658837795025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P08LogY ^ 2) = (q11EdgeS005G021082P08LogY * q11EdgeS005G021082P08LogY) := pow_two q11EdgeS005G021082P08LogY
  have hBridge10 : (q11EdgeS005G021082P08LogY ^ 2) = N3.frac (9798297690432354762961) (1001050829405658837795025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1001050829405658837795025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1001050829405658837795025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (9798297690432354762961 : Int) * (1001050829405658837795025 : Int) = (9798297690432354762961 : Int) * 1 * 1001050829405658837795025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P08LogP0 * (q11EdgeS005G021082P08LogY ^ 2)) = N3.frac (9798297690432354762961) (1001050829405658837795025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1001050829405658837795025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1001050829405658837795025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9798297690432354762961 : Int) * 1001050829405658837795025 = (9798297690432354762961 : Int) * 1001050829405658837795025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P08LogP0 * (q11EdgeS005G021082P08LogY ^ 2)) = q11EdgeS005G021082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P08LogY ^ 2) 0 q11EdgeS005G021082P08LogP0 q11EdgeS005G021082P08LogP1 q11EdgeS005G021082P08LogP0_exact hBridge19
theorem q11EdgeS005G021082P08LogP2_exact : (q11EdgeS005G021082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G021082P08LogP2 := by
  have hBridge1 : q11EdgeS005G021082P08LogP2 = N3.frac (96006637630332017450549458361235062497487521) (1002102763053757472896331709332660403403914750625) := by simp only [q11EdgeS005G021082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P08LogP1 = N3.frac (9798297690432354762961) (1001050829405658837795025) := by simp only [q11EdgeS005G021082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P08LogY = N3.frac (-98986351031) (1000525276745) := by simp only [q11EdgeS005G021082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1000525276745 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1000525276745 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1001050829405658837795025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-98986351031 : Int) * (-98986351031 : Int) * (1001050829405658837795025 : Int) = (9798297690432354762961 : Int) * 1000525276745 * 1000525276745 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P08LogY * q11EdgeS005G021082P08LogY) = N3.frac (9798297690432354762961) (1001050829405658837795025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P08LogY ^ 2) = (q11EdgeS005G021082P08LogY * q11EdgeS005G021082P08LogY) := pow_two q11EdgeS005G021082P08LogY
  have hBridge10 : (q11EdgeS005G021082P08LogY ^ 2) = N3.frac (9798297690432354762961) (1001050829405658837795025) := hBridge9.trans hBridge8
  have hInt11 : (1001050829405658837795025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1001050829405658837795025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1002102763053757472896331709332660403403914750625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9798297690432354762961 : Int) * (9798297690432354762961 : Int) * (1002102763053757472896331709332660403403914750625 : Int) = (96006637630332017450549458361235062497487521 : Int) * 1001050829405658837795025 * 1001050829405658837795025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P08LogP1 * (q11EdgeS005G021082P08LogY ^ 2)) = N3.frac (96006637630332017450549458361235062497487521) (1002102763053757472896331709332660403403914750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1002102763053757472896331709332660403403914750625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1002102763053757472896331709332660403403914750625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (96006637630332017450549458361235062497487521 : Int) * 1002102763053757472896331709332660403403914750625 = (96006637630332017450549458361235062497487521 : Int) * 1002102763053757472896331709332660403403914750625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P08LogP1 * (q11EdgeS005G021082P08LogY ^ 2)) = q11EdgeS005G021082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P08LogY ^ 2) 1 q11EdgeS005G021082P08LogP1 q11EdgeS005G021082P08LogP2 q11EdgeS005G021082P08LogP1_exact hBridge19
theorem q11EdgeS005G021082P08LogP3_exact : (q11EdgeS005G021082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G021082P08LogP3 := by
  have hBridge1 : q11EdgeS005G021082P08LogP3 = N3.frac (940701615759458207574103269240201925025116332775429727800010509681) (1003155802104666332019388462818445211266478465531465754326879847740640625) := by simp only [q11EdgeS005G021082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P08LogP2 = N3.frac (96006637630332017450549458361235062497487521) (1002102763053757472896331709332660403403914750625) := by simp only [q11EdgeS005G021082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P08LogY = N3.frac (-98986351031) (1000525276745) := by simp only [q11EdgeS005G021082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1000525276745 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1000525276745 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1001050829405658837795025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-98986351031 : Int) * (-98986351031 : Int) * (1001050829405658837795025 : Int) = (9798297690432354762961 : Int) * 1000525276745 * 1000525276745 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P08LogY * q11EdgeS005G021082P08LogY) = N3.frac (9798297690432354762961) (1001050829405658837795025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P08LogY ^ 2) = (q11EdgeS005G021082P08LogY * q11EdgeS005G021082P08LogY) := pow_two q11EdgeS005G021082P08LogY
  have hBridge10 : (q11EdgeS005G021082P08LogY ^ 2) = N3.frac (9798297690432354762961) (1001050829405658837795025) := hBridge9.trans hBridge8
  have hInt11 : (1002102763053757472896331709332660403403914750625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1001050829405658837795025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1003155802104666332019388462818445211266478465531465754326879847740640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (96006637630332017450549458361235062497487521 : Int) * (9798297690432354762961 : Int) * (1003155802104666332019388462818445211266478465531465754326879847740640625 : Int) = (940701615759458207574103269240201925025116332775429727800010509681 : Int) * 1002102763053757472896331709332660403403914750625 * 1001050829405658837795025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P08LogP2 * (q11EdgeS005G021082P08LogY ^ 2)) = N3.frac (940701615759458207574103269240201925025116332775429727800010509681) (1003155802104666332019388462818445211266478465531465754326879847740640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1003155802104666332019388462818445211266478465531465754326879847740640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1003155802104666332019388462818445211266478465531465754326879847740640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (940701615759458207574103269240201925025116332775429727800010509681 : Int) * 1003155802104666332019388462818445211266478465531465754326879847740640625 = (940701615759458207574103269240201925025116332775429727800010509681 : Int) * 1003155802104666332019388462818445211266478465531465754326879847740640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P08LogP2 * (q11EdgeS005G021082P08LogY ^ 2)) = q11EdgeS005G021082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P08LogY ^ 2) 2 q11EdgeS005G021082P08LogP2 q11EdgeS005G021082P08LogP3 q11EdgeS005G021082P08LogP2_exact hBridge19
theorem q11EdgeS005G021082P08LogP4_exact : (q11EdgeS005G021082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G021082P08LogP4 := by
  have hBridge1 : q11EdgeS005G021082P08LogP4 = N3.frac (9217274469081883775023586822147205930921633221280774456688742274190951232816437550725441) (1004209947719975193245513102865743591121250947033735074454204435428885432854261129522455937890625) := by simp only [q11EdgeS005G021082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P08LogP3 = N3.frac (940701615759458207574103269240201925025116332775429727800010509681) (1003155802104666332019388462818445211266478465531465754326879847740640625) := by simp only [q11EdgeS005G021082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P08LogY = N3.frac (-98986351031) (1000525276745) := by simp only [q11EdgeS005G021082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1000525276745 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1000525276745 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1001050829405658837795025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-98986351031 : Int) * (-98986351031 : Int) * (1001050829405658837795025 : Int) = (9798297690432354762961 : Int) * 1000525276745 * 1000525276745 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P08LogY * q11EdgeS005G021082P08LogY) = N3.frac (9798297690432354762961) (1001050829405658837795025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P08LogY ^ 2) = (q11EdgeS005G021082P08LogY * q11EdgeS005G021082P08LogY) := pow_two q11EdgeS005G021082P08LogY
  have hBridge10 : (q11EdgeS005G021082P08LogY ^ 2) = N3.frac (9798297690432354762961) (1001050829405658837795025) := hBridge9.trans hBridge8
  have hInt11 : (1003155802104666332019388462818445211266478465531465754326879847740640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1001050829405658837795025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1004209947719975193245513102865743591121250947033735074454204435428885432854261129522455937890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (940701615759458207574103269240201925025116332775429727800010509681 : Int) * (9798297690432354762961 : Int) * (1004209947719975193245513102865743591121250947033735074454204435428885432854261129522455937890625 : Int) = (9217274469081883775023586822147205930921633221280774456688742274190951232816437550725441 : Int) * 1003155802104666332019388462818445211266478465531465754326879847740640625 * 1001050829405658837795025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P08LogP3 * (q11EdgeS005G021082P08LogY ^ 2)) = N3.frac (9217274469081883775023586822147205930921633221280774456688742274190951232816437550725441) (1004209947719975193245513102865743591121250947033735074454204435428885432854261129522455937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1004209947719975193245513102865743591121250947033735074454204435428885432854261129522455937890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1004209947719975193245513102865743591121250947033735074454204435428885432854261129522455937890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9217274469081883775023586822147205930921633221280774456688742274190951232816437550725441 : Int) * 1004209947719975193245513102865743591121250947033735074454204435428885432854261129522455937890625 = (9217274469081883775023586822147205930921633221280774456688742274190951232816437550725441 : Int) * 1004209947719975193245513102865743591121250947033735074454204435428885432854261129522455937890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P08LogP3 * (q11EdgeS005G021082P08LogY ^ 2)) = q11EdgeS005G021082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P08LogY ^ 2) 3 q11EdgeS005G021082P08LogP3 q11EdgeS005G021082P08LogP4 q11EdgeS005G021082P08LogP3_exact hBridge19
theorem q11EdgeS005G021082P08LogP5_exact : (q11EdgeS005G021082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G021082P08LogP5 := by
  have hBridge1 : q11EdgeS005G021082P08LogP5 = N3.frac (90313599142486130731888465437809083445577196848414747272038140575258708810323001035617807956199647457147190801) (1005265201062494467352144044401013276380158266965443570938784176856258941709059082065681692292727463225170702724619140625) := by simp only [q11EdgeS005G021082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P08LogP4 = N3.frac (9217274469081883775023586822147205930921633221280774456688742274190951232816437550725441) (1004209947719975193245513102865743591121250947033735074454204435428885432854261129522455937890625) := by simp only [q11EdgeS005G021082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P08LogY = N3.frac (-98986351031) (1000525276745) := by simp only [q11EdgeS005G021082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1000525276745 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1000525276745 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1001050829405658837795025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-98986351031 : Int) * (-98986351031 : Int) * (1001050829405658837795025 : Int) = (9798297690432354762961 : Int) * 1000525276745 * 1000525276745 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P08LogY * q11EdgeS005G021082P08LogY) = N3.frac (9798297690432354762961) (1001050829405658837795025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P08LogY ^ 2) = (q11EdgeS005G021082P08LogY * q11EdgeS005G021082P08LogY) := pow_two q11EdgeS005G021082P08LogY
  have hBridge10 : (q11EdgeS005G021082P08LogY ^ 2) = N3.frac (9798297690432354762961) (1001050829405658837795025) := hBridge9.trans hBridge8
  have hInt11 : (1004209947719975193245513102865743591121250947033735074454204435428885432854261129522455937890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1001050829405658837795025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1005265201062494467352144044401013276380158266965443570938784176856258941709059082065681692292727463225170702724619140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9217274469081883775023586822147205930921633221280774456688742274190951232816437550725441 : Int) * (9798297690432354762961 : Int) * (1005265201062494467352144044401013276380158266965443570938784176856258941709059082065681692292727463225170702724619140625 : Int) = (90313599142486130731888465437809083445577196848414747272038140575258708810323001035617807956199647457147190801 : Int) * 1004209947719975193245513102865743591121250947033735074454204435428885432854261129522455937890625 * 1001050829405658837795025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P08LogP4 * (q11EdgeS005G021082P08LogY ^ 2)) = N3.frac (90313599142486130731888465437809083445577196848414747272038140575258708810323001035617807956199647457147190801) (1005265201062494467352144044401013276380158266965443570938784176856258941709059082065681692292727463225170702724619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1005265201062494467352144044401013276380158266965443570938784176856258941709059082065681692292727463225170702724619140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1005265201062494467352144044401013276380158266965443570938784176856258941709059082065681692292727463225170702724619140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (90313599142486130731888465437809083445577196848414747272038140575258708810323001035617807956199647457147190801 : Int) * 1005265201062494467352144044401013276380158266965443570938784176856258941709059082065681692292727463225170702724619140625 = (90313599142486130731888465437809083445577196848414747272038140575258708810323001035617807956199647457147190801 : Int) * 1005265201062494467352144044401013276380158266965443570938784176856258941709059082065681692292727463225170702724619140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P08LogP4 * (q11EdgeS005G021082P08LogY ^ 2)) = q11EdgeS005G021082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P08LogY ^ 2) 4 q11EdgeS005G021082P08LogP4 q11EdgeS005G021082P08LogP5 q11EdgeS005G021082P08LogP4_exact hBridge19
theorem q11EdgeS005G021082P08LogP6_exact : (q11EdgeS005G021082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G021082P08LogP6 := by
  have hBridge1 : q11EdgeS005G021082P08LogP6 = N3.frac (884919529892455350356705124153745275904070275956782696444768308695871449340337684430099698842695321735272812062154189774053394721761) (1006321563296256480489570866994762035175193278514810753548262892864396589799635479581524655247054427359552419333901217276256897912517285400390625) := by simp only [q11EdgeS005G021082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P08LogP5 = N3.frac (90313599142486130731888465437809083445577196848414747272038140575258708810323001035617807956199647457147190801) (1005265201062494467352144044401013276380158266965443570938784176856258941709059082065681692292727463225170702724619140625) := by simp only [q11EdgeS005G021082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P08LogY = N3.frac (-98986351031) (1000525276745) := by simp only [q11EdgeS005G021082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1000525276745 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1000525276745 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1001050829405658837795025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-98986351031 : Int) * (-98986351031 : Int) * (1001050829405658837795025 : Int) = (9798297690432354762961 : Int) * 1000525276745 * 1000525276745 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P08LogY * q11EdgeS005G021082P08LogY) = N3.frac (9798297690432354762961) (1001050829405658837795025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P08LogY ^ 2) = (q11EdgeS005G021082P08LogY * q11EdgeS005G021082P08LogY) := pow_two q11EdgeS005G021082P08LogY
  have hBridge10 : (q11EdgeS005G021082P08LogY ^ 2) = N3.frac (9798297690432354762961) (1001050829405658837795025) := hBridge9.trans hBridge8
  have hInt11 : (1005265201062494467352144044401013276380158266965443570938784176856258941709059082065681692292727463225170702724619140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1001050829405658837795025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1006321563296256480489570866994762035175193278514810753548262892864396589799635479581524655247054427359552419333901217276256897912517285400390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (90313599142486130731888465437809083445577196848414747272038140575258708810323001035617807956199647457147190801 : Int) * (9798297690432354762961 : Int) * (1006321563296256480489570866994762035175193278514810753548262892864396589799635479581524655247054427359552419333901217276256897912517285400390625 : Int) = (884919529892455350356705124153745275904070275956782696444768308695871449340337684430099698842695321735272812062154189774053394721761 : Int) * 1005265201062494467352144044401013276380158266965443570938784176856258941709059082065681692292727463225170702724619140625 * 1001050829405658837795025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P08LogP5 * (q11EdgeS005G021082P08LogY ^ 2)) = N3.frac (884919529892455350356705124153745275904070275956782696444768308695871449340337684430099698842695321735272812062154189774053394721761) (1006321563296256480489570866994762035175193278514810753548262892864396589799635479581524655247054427359552419333901217276256897912517285400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1006321563296256480489570866994762035175193278514810753548262892864396589799635479581524655247054427359552419333901217276256897912517285400390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1006321563296256480489570866994762035175193278514810753548262892864396589799635479581524655247054427359552419333901217276256897912517285400390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (884919529892455350356705124153745275904070275956782696444768308695871449340337684430099698842695321735272812062154189774053394721761 : Int) * 1006321563296256480489570866994762035175193278514810753548262892864396589799635479581524655247054427359552419333901217276256897912517285400390625 = (884919529892455350356705124153745275904070275956782696444768308695871449340337684430099698842695321735272812062154189774053394721761 : Int) * 1006321563296256480489570866994762035175193278514810753548262892864396589799635479581524655247054427359552419333901217276256897912517285400390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P08LogP5 * (q11EdgeS005G021082P08LogY ^ 2)) = q11EdgeS005G021082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P08LogY ^ 2) 5 q11EdgeS005G021082P08LogP5 q11EdgeS005G021082P08LogP6 q11EdgeS005G021082P08LogP5_exact hBridge19
def q11EdgeS005G021082P08LogPositive : QI := ⟨((135962588535 : Rat) / 274877906944), ((543850354143 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G021082P08LogPositive_exact : logPos q11EdgeS005G021082P08LogArgument q11EdgeS005G021082P08LogK = q11EdgeS005G021082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G021082P08LogArgument q11EdgeS005G021082P08LogK q11EdgeS005G021082P08LogDown q11EdgeS005G021082P08LogUp q11EdgeS005G021082P08LogY q11EdgeS005G021082P08LogH0 q11EdgeS005G021082P08LogP6 q11EdgeS005G021082P08LogPositive
    q11EdgeS005G021082P08LogDown_exact q11EdgeS005G021082P08LogUp_exact q11EdgeS005G021082P08LogY_exact q11EdgeS005G021082P08LogH0_exact q11EdgeS005G021082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P08LogDown = N3.frac (450769462857) (549755813888) := by simp only [q11EdgeS005G021082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G021082P08LogUp = N3.frac (901538925715) (1099511627776) := by simp only [q11EdgeS005G021082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G021082P08LogY = N3.frac (-98986351031) (1000525276745) := by simp only [q11EdgeS005G021082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G021082P08LogH0 = N3.frac (698935162481128652949202889924566305578054978425362660891539598076828870933837568362075154077066677162495618670124015299388) (696648784336308665875035822769902200531449679007052394660577434561387446604377943871517412758860132015043296988161064453125) := by simp only [q11EdgeS005G021082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G021082P08LogP6 = N3.frac (884919529892455350356705124153745275904070275956782696444768308695871449340337684430099698842695321735272812062154189774053394721761) (1006321563296256480489570866994762035175193278514810753548262892864396589799635479581524655247054427359552419333901217276256897912517285400390625) := by simp only [q11EdgeS005G021082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (450769462857 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G021082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1000525276745 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-98986351031 : Int) * 1 < (0 : Int) * 1000525276745 := by decide +kernel
  have hBridge16 : q11EdgeS005G021082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G021082P08LogY) = N3.frac (98986351031) (1000525276745) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-98986351031) (1000525276745))
  have hInt18 : (1000525276745 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (696648784336308665875035822769902200531449679007052394660577434561387446604377943871517412758860132015043296988161064453125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (697014717742153049076361954163645171643313176164572513974489198056034302705014152820624036123644927535098429222237074000596672705078125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-98986351031 : Int) * (698935162481128652949202889924566305578054978425362660891539598076828870933837568362075154077066677162495618670124015299388 : Int) * (697014717742153049076361954163645171643313176164572513974489198056034302705014152820624036123644927535098429222237074000596672705078125 : Int) = (-69185041341266021753901970673712773434384163464630079984490154073269635125572238317823830909075932932399542337680413170728435127469028 : Int) * 1000525276745 * 696648784336308665875035822769902200531449679007052394660577434561387446604377943871517412758860132015043296988161064453125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082P08LogY * q11EdgeS005G021082P08LogH0) = N3.frac (-69185041341266021753901970673712773434384163464630079984490154073269635125572238317823830909075932932399542337680413170728435127469028) (697014717742153049076361954163645171643313176164572513974489198056034302705014152820624036123644927535098429222237074000596672705078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (697014717742153049076361954163645171643313176164572513974489198056034302705014152820624036123644927535098429222237074000596672705078125 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (697014717742153049076361954163645171643313176164572513974489198056034302705014152820624036123644927535098429222237074000596672705078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-69185041341266021753901970673712773434384163464630079984490154073269635125572238317823830909075932932399542337680413170728435127469028 : Int) * (697014717742153049076361954163645171643313176164572513974489198056034302705014152820624036123644927535098429222237074000596672705078125 : Int) = (-138370082682532043507803941347425546868768326929260159968980308146539270251144476635647661818151865864799084675360826341456870254938056 : Int) * 1 * 697014717742153049076361954163645171643313176164572513974489198056034302705014152820624036123644927535098429222237074000596672705078125 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G021082P08LogY * q11EdgeS005G021082P08LogH0)) = N3.frac (-138370082682532043507803941347425546868768326929260159968980308146539270251144476635647661818151865864799084675360826341456870254938056) (697014717742153049076361954163645171643313176164572513974489198056034302705014152820624036123644927535098429222237074000596672705078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1000525276745 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1006321563296256480489570866994762035175193278514810753548262892864396589799635479581524655247054427359552419333901217276256897912517285400390625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1006850160611448049564327584786223871709079679544894891775177721597164683766714532308425752480099847279993683973385803975819307901636569774821978209228515625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (98986351031 : Int) * (884919529892455350356705124153745275904070275956782696444768308695871449340337684430099698842695321735272812062154189774053394721761 : Int) * (1006850160611448049564327584786223871709079679544894891775177721597164683766714532308425752480099847279993683973385803975819307901636569774821978209228515625 : Int) = (87594955220122082988902904484039066693998246217551131375668551508033701104853399419075551971970423567469198629334885619021839905665436920485591 : Int) * 1000525276745 * 1006321563296256480489570866994762035175193278514810753548262892864396589799635479581524655247054427359552419333901217276256897912517285400390625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G021082P08LogY) * q11EdgeS005G021082P08LogP6) = N3.frac (87594955220122082988902904484039066693998246217551131375668551508033701104853399419075551971970423567469198629334885619021839905665436920485591) (1006850160611448049564327584786223871709079679544894891775177721597164683766714532308425752480099847279993683973385803975819307901636569774821978209228515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1000525276745 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1000525276745 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1001050829405658837795025 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-98986351031 : Int) * (-98986351031 : Int) * (1001050829405658837795025 : Int) = (9798297690432354762961 : Int) * 1000525276745 * 1000525276745 := by decide +kernel
  have hBridge37 : (q11EdgeS005G021082P08LogY * q11EdgeS005G021082P08LogY) = N3.frac (9798297690432354762961) (1001050829405658837795025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G021082P08LogY ^ 2) = (q11EdgeS005G021082P08LogY * q11EdgeS005G021082P08LogY) := pow_two q11EdgeS005G021082P08LogY
  have hBridge39 : (q11EdgeS005G021082P08LogY ^ 2) = N3.frac (9798297690432354762961) (1001050829405658837795025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1001050829405658837795025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1001050829405658837795025 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 1001050829405658837795025 - (9798297690432354762961 : Int) * 1) * (1001050829405658837795025 : Int) = (991252531715226483032064 : Int) * 1 * 1001050829405658837795025 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G021082P08LogY ^ 2)) = N3.frac (991252531715226483032064) (1001050829405658837795025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1006850160611448049564327584786223871709079679544894891775177721597164683766714532308425752480099847279993683973385803975819307901636569774821978209228515625 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1001050829405658837795025 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (996995098996656854947500584971307963714890659987680677127796694161886574768183691589895682072224381504325992866744185617685701577671884011680563200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (991252531715226483032064 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (87594955220122082988902904484039066693998246217551131375668551508033701104853399419075551971970423567469198629334885619021839905665436920485591 : Int) * 1001050829405658837795025 * (996995098996656854947500584971307963714890659987680677127796694161886574768183691589895682072224381504325992866744185617685701577671884011680563200000000000 : Int) = (87594955220122082988902904484039066693998246217551131375668551508033701104853399419075551971970423567469198629334885619021839905665436920485591 : Int) * 1006850160611448049564327584786223871709079679544894891775177721597164683766714532308425752480099847279993683973385803975819307901636569774821978209228515625 * (991252531715226483032064 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G021082P08LogY) * q11EdgeS005G021082P08LogP6) / ((1 : Rat) - (q11EdgeS005G021082P08LogY ^ 2))) = N3.frac (87594955220122082988902904484039066693998246217551131375668551508033701104853399419075551971970423567469198629334885619021839905665436920485591) (996995098996656854947500584971307963714890659987680677127796694161886574768183691589895682072224381504325992866744185617685701577671884011680563200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (996995098996656854947500584971307963714890659987680677127796694161886574768183691589895682072224381504325992866744185617685701577671884011680563200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (498497549498328427473750292485653981857445329993840338563898347080943287384091845794947841036112190752162996433372092808842850788835942005840281600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (87594955220122082988902904484039066693998246217551131375668551508033701104853399419075551971970423567469198629334885619021839905665436920485591 : Int) * (498497549498328427473750292485653981857445329993840338563898347080943287384091845794947841036112190752162996433372092808842850788835942005840281600000000000 : Int) = (87594955220122082988902904484039066693998246217551131375668551508033701104853399419075551971970423567469198629334885619021839905665436920485591 : Int) * 1 * 996995098996656854947500584971307963714890659987680677127796694161886574768183691589895682072224381504325992866744185617685701577671884011680563200000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G021082P08LogY) * q11EdgeS005G021082P08LogP6) / ((1 : Rat) - (q11EdgeS005G021082P08LogY ^ 2)))) = N3.frac (87594955220122082988902904484039066693998246217551131375668551508033701104853399419075551971970423567469198629334885619021839905665436920485591) (498497549498328427473750292485653981857445329993840338563898347080943287384091845794947841036112190752162996433372092808842850788835942005840281600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G021082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G021082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G021082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G021082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((901538925715 : Int) * 549755813888 - (450769462857 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G021082P08LogUp - q11EdgeS005G021082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (901538925714 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (450769462857 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (901538925714 : Int) = (1 : Int) * 1099511627776 * (450769462857 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G021082P08LogUp - q11EdgeS005G021082P08LogDown) / q11EdgeS005G021082P08LogDown) = N3.frac (1) (901538925714) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (697014717742153049076361954163645171643313176164572513974489198056034302705014152820624036123644927535098429222237074000596672705078125 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (498497549498328427473750292485653981857445329993840338563898347080943287384091845794947841036112190752162996433372092808842850788835942005840281600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (1096694608896322540442250643468438760086379725986448744840576363578075232245002060748885250279446819654758592153418604179454271735439072412848619520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-138370082682532043507803941347425546868768326929260159968980308146539270251144476635647661818151865864799084675360826341456870254938056 : Int) * 498497549498328427473750292485653981857445329993840338563898347080943287384091845794947841036112190752162996433372092808842850788835942005840281600000000000 - (87594955220122082988902904484039066693998246217551131375668551508033701104853399419075551971970423567469198629334885619021839905665436920485591 : Int) * 697014717742153049076361954163645171643313176164572513974489198056034302705014152820624036123644927535098429222237074000596672705078125) * (1096694608896322540442250643468438760086379725986448744840576363578075232245002060748885250279446819654758592153418604179454271735439072412848619520000000000 : Int) = (-217713801226708748916716129624533407237829027991058982289179776902848602858541298896842321148242196165243331283975347650138554682886748369473207236766944217 : Int) * 697014717742153049076361954163645171643313176164572513974489198056034302705014152820624036123644927535098429222237074000596672705078125 * 498497549498328427473750292485653981857445329993840338563898347080943287384091845794947841036112190752162996433372092808842850788835942005840281600000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G021082P08LogY * q11EdgeS005G021082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082P08LogY) * q11EdgeS005G021082P08LogP6) / ((1 : Rat) - (q11EdgeS005G021082P08LogY ^ 2))))) = N3.frac (-217713801226708748916716129624533407237829027991058982289179776902848602858541298896842321148242196165243331283975347650138554682886748369473207236766944217) (1096694608896322540442250643468438760086379725986448744840576363578075232245002060748885250279446819654758592153418604179454271735439072412848619520000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G021082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1096694608896322540442250643468438760086379725986448744840576363578075232245002060748885250279446819654758592153418604179454271735439072412848619520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (53549541450015749045031769700607361332342760057932067619168767752835704699462991247504162611301114240955009382491142782199915612081985957658624000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-217713801226708748916716129624533407237829027991058982289179776902848602858541298896842321148242196165243331283975347650138554682886748369473207236766944217 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1096694608896322540442250643468438760086379725986448744840576363578075232245002060748885250279446819654758592153418604179454271735439072412848619520000000000) * (53549541450015749045031769700607361332342760057932067619168767752835704699462991247504162611301114240955009382491142782199915612081985957658624000000000000000000000 : Int) = (26487156975833453831819969850105853071071480814262910582345849466050623458997508484480859017792371144725268339605336044734945134818130972481027251805566328442759083 : Int) * 1096694608896322540442250643468438760086379725986448744840576363578075232245002060748885250279446819654758592153418604179454271735439072412848619520000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G021082P08LogY * q11EdgeS005G021082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082P08LogY) * q11EdgeS005G021082P08LogP6) / ((1 : Rat) - (q11EdgeS005G021082P08LogY ^ 2))))) + ((q11EdgeS005G021082P08LogK : Rat) * L2.lo)) = N3.frac (26487156975833453831819969850105853071071480814262910582345849466050623458997508484480859017792371144725268339605336044734945134818130972481027251805566328442759083) (53549541450015749045031769700607361332342760057932067619168767752835704699462991247504162611301114240955009382491142782199915612081985957658624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (697014717742153049076361954163645171643313176164572513974489198056034302705014152820624036123644927535098429222237074000596672705078125 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (498497549498328427473750292485653981857445329993840338563898347080943287384091845794947841036112190752162996433372092808842850788835942005840281600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (5483473044481612702211253217342193800431898629932243724202881817890376161225010303744426251397234098273792960767093020897271358677195362064243097600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-138370082682532043507803941347425546868768326929260159968980308146539270251144476635647661818151865864799084675360826341456870254938056 : Int) * 498497549498328427473750292485653981857445329993840338563898347080943287384091845794947841036112190752162996433372092808842850788835942005840281600000000000 + (87594955220122082988902904484039066693998246217551131375668551508033701104853399419075551971970423567469198629334885619021839905665436920485591 : Int) * 697014717742153049076361954163645171643313176164572513974489198056034302705014152820624036123644927535098429222237074000596672705078125) * (5483473044481612702211253217342193800431898629932243724202881817890376161225010303744426251397234098273792960767093020897271358677195362064243097600000000000 : Int) = (-1088569006131616655568737962296911172290496280488026950029112759623978306159529753059904830953991318682833307101392415880847405930815261369441396571584038083 : Int) * 697014717742153049076361954163645171643313176164572513974489198056034302705014152820624036123644927535098429222237074000596672705078125 * 498497549498328427473750292485653981857445329993840338563898347080943287384091845794947841036112190752162996433372092808842850788835942005840281600000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G021082P08LogY * q11EdgeS005G021082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082P08LogY) * q11EdgeS005G021082P08LogP6) / ((1 : Rat) - (q11EdgeS005G021082P08LogY ^ 2))))) = N3.frac (-1088569006131616655568737962296911172290496280488026950029112759623978306159529753059904830953991318682833307101392415880847405930815261369441396571584038083) (5483473044481612702211253217342193800431898629932243724202881817890376161225010303744426251397234098273792960767093020897271358677195362064243097600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5483473044481612702211253217342193800431898629932243724202881817890376161225010303744426251397234098273792960767093020897271358677195362064243097600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (901538925714 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (609274782720179189134583690815799311159099847770249302689209090876708462358334478193825139044137122030421440085232557877474595408577262451582566400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-1088569006131616655568737962296911172290496280488026950029112759623978306159529753059904830953991318682833307101392415880847405930815261369441396571584038083 : Int) * 901538925714 + (1 : Int) * 5483473044481612702211253217342193800431898629932243724202881817890376161225010303744426251397234098273792960767093020897271358677195362064243097600000000000) * (609274782720179189134583690815799311159099847770249302689209090876708462358334478193825139044137122030421440085232557877474595408577262451582566400000000000 : Int) = (-120952111791726034228194426246005234006222138922518671531285493777176355776550290788819687362502631568196275868870443354233025164366976645986248685731559787 : Int) * 5483473044481612702211253217342193800431898629932243724202881817890376161225010303744426251397234098273792960767093020897271358677195362064243097600000000000 * 901538925714 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G021082P08LogY * q11EdgeS005G021082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082P08LogY) * q11EdgeS005G021082P08LogP6) / ((1 : Rat) - (q11EdgeS005G021082P08LogY ^ 2))))) + ((q11EdgeS005G021082P08LogUp - q11EdgeS005G021082P08LogDown) / q11EdgeS005G021082P08LogDown)) = N3.frac (-120952111791726034228194426246005234006222138922518671531285493777176355776550290788819687362502631568196275868870443354233025164366976645986248685731559787) (609274782720179189134583690815799311159099847770249302689209090876708462358334478193825139044137122030421440085232557877474595408577262451582566400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G021082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (609274782720179189134583690815799311159099847770249302689209090876708462358334478193825139044137122030421440085232557877474595408577262451582566400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (5949949050001749893892418855623040148038084450881340846574307528092856077718110138611573623477901582328334375832349198022212845786887328628736000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-120952111791726034228194426246005234006222138922518671531285493777176355776550290788819687362502631568196275868870443354233025164366976645986248685731559787 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 609274782720179189134583690815799311159099847770249302689209090876708462358334478193825139044137122030421440085232557877474595408577262451582566400000000000) * (5949949050001749893892418855623040148038084450881340846574307528092856077718110138611573623477901582328334375832349198022212845786887328628736000000000000000000000 : Int) = (2943017441767963442831683157122331702813668379178050244245851046520368813182835967896663150023709974214477080975506068947187198026556702079475108459003765621313773 : Int) * 609274782720179189134583690815799311159099847770249302689209090876708462358334478193825139044137122030421440085232557877474595408577262451582566400000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G021082P08LogY * q11EdgeS005G021082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082P08LogY) * q11EdgeS005G021082P08LogP6) / ((1 : Rat) - (q11EdgeS005G021082P08LogY ^ 2))))) + ((q11EdgeS005G021082P08LogUp - q11EdgeS005G021082P08LogDown) / q11EdgeS005G021082P08LogDown)) + ((q11EdgeS005G021082P08LogK : Rat) * L2.hi)) = N3.frac (2943017441767963442831683157122331702813668379178050244245851046520368813182835967896663150023709974214477080975506068947187198026556702079475108459003765621313773) (5949949050001749893892418855623040148038084450881340846574307528092856077718110138611573623477901582328334375832349198022212845786887328628736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (53549541450015749045031769700607361332342760057932067619168767752835704699462991247504162611301114240955009382491142782199915612081985957658624000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (543850354140 : Int) * 53549541450015749045031769700607361332342760057932067619168767752835704699462991247504162611301114240955009382491142782199915612081985957658624000000000000000000000 ≤ (26487156975833453831819969850105853071071480814262910582345849466050623458997508484480859017792371144725268339605336044734945134818130972481027251805566328442759083 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (26487156975833453831819969850105853071071480814262910582345849466050623458997508484480859017792371144725268339605336044734945134818130972481027251805566328442759083 : Int) * 1099511627776 < ((543850354140 : Int)+1) * 53549541450015749045031769700607361332342760057932067619168767752835704699462991247504162611301114240955009382491142782199915612081985957658624000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G021082P08LogY * q11EdgeS005G021082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082P08LogY) * q11EdgeS005G021082P08LogP6) / ((1 : Rat) - (q11EdgeS005G021082P08LogY ^ 2))))) + ((q11EdgeS005G021082P08LogK : Rat) * L2.lo))) = N3.frac (543850354140) 1099511627776 := root129_rdn_cert (543850354140 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5949949050001749893892418855623040148038084450881340846574307528092856077718110138611573623477901582328334375832349198022212845786887328628736000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((543850354143 : Int)-1) * 5949949050001749893892418855623040148038084450881340846574307528092856077718110138611573623477901582328334375832349198022212845786887328628736000000000000000000000 < (2943017441767963442831683157122331702813668379178050244245851046520368813182835967896663150023709974214477080975506068947187198026556702079475108459003765621313773 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (2943017441767963442831683157122331702813668379178050244245851046520368813182835967896663150023709974214477080975506068947187198026556702079475108459003765621313773 : Int) * 1099511627776 ≤ (543850354143 : Int) * 5949949050001749893892418855623040148038084450881340846574307528092856077718110138611573623477901582328334375832349198022212845786887328628736000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G021082P08LogY * q11EdgeS005G021082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082P08LogY) * q11EdgeS005G021082P08LogP6) / ((1 : Rat) - (q11EdgeS005G021082P08LogY ^ 2))))) + ((q11EdgeS005G021082P08LogUp - q11EdgeS005G021082P08LogDown) / q11EdgeS005G021082P08LogDown)) + ((q11EdgeS005G021082P08LogK : Rat) * L2.hi))) = N3.frac (543850354143) 1099511627776 := root129_rup_cert (543850354143 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G021082P08LogPositive.lo = N3.frac (135962588535) (274877906944) := by simp only [q11EdgeS005G021082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G021082P08LogPositive.hi = N3.frac (543850354143) (1099511627776) := by simp only [q11EdgeS005G021082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (543850354140 : Int) * 274877906944 = (135962588535 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G021082P08LogY * q11EdgeS005G021082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082P08LogY) * q11EdgeS005G021082P08LogP6) / ((1 : Rat) - (q11EdgeS005G021082P08LogY ^ 2))))) + ((q11EdgeS005G021082P08LogK : Rat) * L2.lo))) = q11EdgeS005G021082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (543850354143 : Int) * 1099511627776 = (543850354143 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G021082P08LogY * q11EdgeS005G021082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082P08LogY) * q11EdgeS005G021082P08LogP6) / ((1 : Rat) - (q11EdgeS005G021082P08LogY ^ 2))))) + ((q11EdgeS005G021082P08LogUp - q11EdgeS005G021082P08LogDown) / q11EdgeS005G021082P08LogDown)) + ((q11EdgeS005G021082P08LogK : Rat) * L2.hi))) = q11EdgeS005G021082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G021082P08LogValue : QI := ⟨((135962588535 : Rat) / 274877906944), ((543850354143 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G021082P08LogValue_exact : logI q11EdgeS005G021082P08LogArgument = q11EdgeS005G021082P08LogValue := by
  refine q11LogI082_exact q11EdgeS005G021082P08LogArgument q11EdgeS005G021082P08LogK q11EdgeS005G021082P08LogPositive q11EdgeS005G021082P08LogValue q11EdgeS005G021082P08LogK_exact q11EdgeS005G021082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P08LogArgument = N3.frac (1107683881303050489483319793573549317255433921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (675462408030653980970098047889188498025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 675462408030653980970098047889188498025000000 < (1107683881303050489483319793573549317255433921 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G021082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082P08LogPositive.lo = N3.frac (135962588535) (274877906944) := by simp only [q11EdgeS005G021082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G021082P08LogPositive.hi = N3.frac (543850354143) (1099511627776) := by simp only [q11EdgeS005G021082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G021082P08LogValue.lo = N3.frac (135962588535) (274877906944) := by simp only [q11EdgeS005G021082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G021082P08LogValue.hi = N3.frac (543850354143) (1099511627776) := by simp only [q11EdgeS005G021082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (135962588535 : Int) * 274877906944 = (135962588535 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G021082P08LogPositive.lo = q11EdgeS005G021082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (543850354143 : Int) * 1099511627776 = (543850354143 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G021082P08LogPositive.hi = q11EdgeS005G021082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G021082P08AtanMagnitude : Rat := ((23607721423284195317089 : Rat) / 23459739352850000000000)
def q11EdgeS005G021082P08AtanReduced : Rat := ((23459739352850000000000 : Rat) / 23607721423284195317089)
def q11EdgeS005G021082P08AtanRatio : Rat := ((23015793141547414048733 : Rat) / 164810103751686781268356)
def q11EdgeS005G021082P08AtanDown : Rat := ((76773606731 : Rat) / 549755813888)
def q11EdgeS005G021082P08AtanUp : Rat := ((153547213463 : Rat) / 1099511627776)
def q11EdgeS005G021082P08AtanIndex : Nat := 3
theorem q11EdgeS005G021082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G021082P08AtanArgument = q11EdgeS005G021082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS005G021082P08AtanArgument = N3.frac (-23607721423284195317089) (23459739352850000000000) := by simp only [q11EdgeS005G021082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-23607721423284195317089 : Int) * 1 < (0 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G021082P08AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G021082P08AtanArgument) = N3.frac (23607721423284195317089) (23459739352850000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-23607721423284195317089) (23459739352850000000000))
  have hBridge8 : q11EdgeS005G021082P08AtanMagnitude = N3.frac (23607721423284195317089) (23459739352850000000000) := by simp only [q11EdgeS005G021082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (23607721423284195317089 : Int) * 23459739352850000000000 = (23607721423284195317089 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G021082P08AtanArgument) = q11EdgeS005G021082P08AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G021082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS005G021082P08AtanMagnitude = q11EdgeS005G021082P08AtanReduced := by
  have hBridge1 : q11EdgeS005G021082P08AtanMagnitude = N3.frac (23607721423284195317089) (23459739352850000000000) := by simp only [q11EdgeS005G021082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 23459739352850000000000 < (23607721423284195317089 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G021082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (23607721423284195317089 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (23607721423284195317089 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 23459739352850000000000 * (23607721423284195317089 : Int) = (23459739352850000000000 : Int) * 1 * (23607721423284195317089 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G021082P08AtanMagnitude) = N3.frac (23459739352850000000000) (23607721423284195317089) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G021082P08AtanReduced = N3.frac (23459739352850000000000) (23607721423284195317089) := by simp only [q11EdgeS005G021082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (23607721423284195317089 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (23607721423284195317089 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (23459739352850000000000 : Int) * 23607721423284195317089 = (23459739352850000000000 : Int) * 23607721423284195317089 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G021082P08AtanMagnitude) = q11EdgeS005G021082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G021082P08AtanIndex_exact : atIdx q11EdgeS005G021082P08AtanReduced = q11EdgeS005G021082P08AtanIndex := by
  have hBridge1 : q11EdgeS005G021082P08AtanReduced = N3.frac (23459739352850000000000) (23607721423284195317089) := by simp only [q11EdgeS005G021082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (23607721423284195317089 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 23607721423284195317089 ≤ (23459739352850000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G021082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (23607721423284195317089 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 23607721423284195317089 ≤ (23459739352850000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G021082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (23607721423284195317089 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 23607721423284195317089 ≤ (23459739352850000000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G021082P08AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G021082P08AtanIndex]
theorem q11EdgeS005G021082P08AtanRatio_exact : (q11EdgeS005G021082P08AtanReduced - (q11EdgeS005G021082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS005G021082P08AtanReduced * ((q11EdgeS005G021082P08AtanIndex : Rat) / 4)) = q11EdgeS005G021082P08AtanRatio := by
  have hBridge1 : q11EdgeS005G021082P08AtanReduced = N3.frac (23459739352850000000000) (23607721423284195317089) := by simp only [q11EdgeS005G021082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G021082P08AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G021082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G021082P08AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G021082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (23607721423284195317089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (94430885693136781268356 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((23459739352850000000000 : Int) * 4 - (3 : Int) * 23607721423284195317089) * (94430885693136781268356 : Int) = (23015793141547414048733 : Int) * 23607721423284195317089 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G021082P08AtanReduced - ((q11EdgeS005G021082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (23015793141547414048733) (94430885693136781268356) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (23607721423284195317089 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (23607721423284195317089 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (23459739352850000000000 : Int) * (3 : Int) * (23607721423284195317089 : Int) = (17594804514637500000000 : Int) * 23607721423284195317089 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082P08AtanReduced * ((q11EdgeS005G021082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (17594804514637500000000) (23607721423284195317089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (23607721423284195317089 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (23607721423284195317089 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 23607721423284195317089 + (17594804514637500000000 : Int) * 1) * (23607721423284195317089 : Int) = (41202525937921695317089 : Int) * 1 * 23607721423284195317089 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G021082P08AtanReduced * ((q11EdgeS005G021082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (41202525937921695317089) (23607721423284195317089) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (94430885693136781268356 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (23607721423284195317089 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (164810103751686781268356 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (41202525937921695317089 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (23015793141547414048733 : Int) * 23607721423284195317089 * (164810103751686781268356 : Int) = (23015793141547414048733 : Int) * 94430885693136781268356 * (41202525937921695317089 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G021082P08AtanReduced - ((q11EdgeS005G021082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G021082P08AtanReduced * ((q11EdgeS005G021082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (23015793141547414048733) (164810103751686781268356) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G021082P08AtanRatio = N3.frac (23015793141547414048733) (164810103751686781268356) := by simp only [q11EdgeS005G021082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (164810103751686781268356 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (164810103751686781268356 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (23015793141547414048733 : Int) * 164810103751686781268356 = (23015793141547414048733 : Int) * 164810103751686781268356 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G021082P08AtanReduced - ((q11EdgeS005G021082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G021082P08AtanReduced * ((q11EdgeS005G021082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G021082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G021082P08AtanDown_exact : rdn q11EdgeS005G021082P08AtanRatio = q11EdgeS005G021082P08AtanDown := by
  have hBridge1 : q11EdgeS005G021082P08AtanRatio = N3.frac (23015793141547414048733) (164810103751686781268356) := by simp only [q11EdgeS005G021082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (164810103751686781268356 : Nat) := by decide +kernel
  have hInt3 : (153547213462 : Int) * 164810103751686781268356 ≤ (23015793141547414048733 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (23015793141547414048733 : Int) * 1099511627776 < ((153547213462 : Int)+1) * 164810103751686781268356 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G021082P08AtanRatio) = N3.frac (153547213462) 1099511627776 := root129_rdn_cert (153547213462 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G021082P08AtanDown = N3.frac (76773606731) (549755813888) := by simp only [q11EdgeS005G021082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (153547213462 : Int) * 549755813888 = (76773606731 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G021082P08AtanRatio) = q11EdgeS005G021082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G021082P08AtanUp_exact : rup q11EdgeS005G021082P08AtanRatio = q11EdgeS005G021082P08AtanUp := by
  have hBridge1 : q11EdgeS005G021082P08AtanRatio = N3.frac (23015793141547414048733) (164810103751686781268356) := by simp only [q11EdgeS005G021082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (164810103751686781268356 : Nat) := by decide +kernel
  have hInt3 : ((153547213463 : Int)-1) * 164810103751686781268356 < (23015793141547414048733 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (23015793141547414048733 : Int) * 1099511627776 ≤ (153547213463 : Int) * 164810103751686781268356 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G021082P08AtanRatio) = N3.frac (153547213463) 1099511627776 := root129_rup_cert (153547213463 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G021082P08AtanUp = N3.frac (153547213463) (1099511627776) := by simp only [q11EdgeS005G021082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (153547213463 : Int) * 1099511627776 = (153547213463 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G021082P08AtanRatio) = q11EdgeS005G021082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G021082P08AtanH0 : Rat := ((8681642317595813859085108194707585549004432830264716055575144223463350211948033231168840172701068108070362267749629504637 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G021082P08AtanH1 : Rat := ((9525754691016406716398682829889818158954250841299361381401337957622696520358635522107959127358043 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G021082P08AtanH2 : Rat := ((18869111981879172865058047930397704926988276582310399802056521837236232717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G021082P08AtanH3 : Rat := ((8908061627841390799433509195143001802368844514319 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G021082P08AtanH4 : Rat := ((3271498323725853993884735 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G021082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G021082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G021082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G021082P08AtanP1 : Rat := ((5894186690486248506361 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G021082P08AtanP2 : Rat := ((34741436742305235048687210680118303457462321 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G021082P08AtanP3 : Rat := ((204772514054865448066074745366354335171446245629675885685686323881 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G021082P08AtanP4 : Rat := ((1206967426919596182834909208410460757161910530261899180216164877085624099194301134707041 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G021082P08AtanP5 : Rat := ((7114091343599917629606361390716125520869686624618312490932996307890852088404883344980873141758836143559987801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G021082P08AtanP6 : Rat := ((41931782512350067467463344832647601472099118893976162069260806660233921162277021249191392830248810238556064804496354127439630902161 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G021082P08AtanH6_exact : hsum (-q11EdgeS005G021082P08AtanDown ^ 2) 6 0 = q11EdgeS005G021082P08AtanH6 := by
  have hBridge1 : q11EdgeS005G021082P08AtanDown = N3.frac (76773606731) (549755813888) := by simp only [q11EdgeS005G021082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76773606731 : Int) * (76773606731 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5894186690486248506361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G021082P08AtanDown * q11EdgeS005G021082P08AtanDown) = N3.frac (5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P08AtanDown ^ 2) = (q11EdgeS005G021082P08AtanDown * q11EdgeS005G021082P08AtanDown) := pow_two q11EdgeS005G021082P08AtanDown
  have hBridge8 : (q11EdgeS005G021082P08AtanDown ^ 2) = N3.frac (5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P08AtanDown ^ 2)) = N3.frac (-5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G021082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G021082P08AtanH5_exact : hsum (-q11EdgeS005G021082P08AtanDown ^ 2) 5 1 = q11EdgeS005G021082P08AtanH5 := by
  have hBridge1 : q11EdgeS005G021082P08AtanDown = N3.frac (76773606731) (549755813888) := by simp only [q11EdgeS005G021082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76773606731 : Int) * (76773606731 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5894186690486248506361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G021082P08AtanDown * q11EdgeS005G021082P08AtanDown) = N3.frac (5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P08AtanDown ^ 2) = (q11EdgeS005G021082P08AtanDown * q11EdgeS005G021082P08AtanDown) := pow_two q11EdgeS005G021082P08AtanDown
  have hBridge8 : (q11EdgeS005G021082P08AtanDown ^ 2) = N3.frac (5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P08AtanDown ^ 2)) = N3.frac (-5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-5894186690486248506361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P08AtanDown ^ 2)) * q11EdgeS005G021082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G021082P08AtanDown ^ 2)) * q11EdgeS005G021082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G021082P08AtanDown ^ 2)) * q11EdgeS005G021082P08AtanH6)) = q11EdgeS005G021082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P08AtanDown ^ 2) 5 0 q11EdgeS005G021082P08AtanH6 q11EdgeS005G021082P08AtanH5 q11EdgeS005G021082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_aad48d85ed69c871 : q11EdgeS005G021082P08AtanH4 = N3.frac (3271498323725853993884735) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G021082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P08AtanH4_exact : hsum (-q11EdgeS005G021082P08AtanDown ^ 2) 4 2 = q11EdgeS005G021082P08AtanH4 := by
  have hBridge1 : q11EdgeS005G021082P08AtanDown = N3.frac (76773606731) (549755813888) := by simp only [q11EdgeS005G021082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76773606731 : Int) * (76773606731 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5894186690486248506361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G021082P08AtanDown * q11EdgeS005G021082P08AtanDown) = N3.frac (5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P08AtanDown ^ 2) = (q11EdgeS005G021082P08AtanDown * q11EdgeS005G021082P08AtanDown) := pow_two q11EdgeS005G021082P08AtanDown
  have hBridge8 : (q11EdgeS005G021082P08AtanDown ^ 2) = N3.frac (5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P08AtanDown ^ 2)) = N3.frac (-5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P08AtanH4 = N3.frac (3271498323725853993884735) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_aad48d85ed69c871
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5894186690486248506361 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-5894186690486248506361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P08AtanDown ^ 2)) * q11EdgeS005G021082P08AtanH5) = N3.frac (-5894186690486248506361) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-5894186690486248506361 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3271498323725853993884735 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G021082P08AtanDown ^ 2)) * q11EdgeS005G021082P08AtanH5)) = N3.frac (3271498323725853993884735) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3271498323725853993884735 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3271498323725853993884735 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G021082P08AtanDown ^ 2)) * q11EdgeS005G021082P08AtanH5)) = q11EdgeS005G021082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P08AtanDown ^ 2) 4 1 q11EdgeS005G021082P08AtanH5 q11EdgeS005G021082P08AtanH4 q11EdgeS005G021082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d5bd3a3089a9206c : q11EdgeS005G021082P08AtanH3 = N3.frac (8908061627841390799433509195143001802368844514319) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G021082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P08AtanH3_exact : hsum (-q11EdgeS005G021082P08AtanDown ^ 2) 3 3 = q11EdgeS005G021082P08AtanH3 := by
  have hBridge1 : q11EdgeS005G021082P08AtanDown = N3.frac (76773606731) (549755813888) := by simp only [q11EdgeS005G021082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76773606731 : Int) * (76773606731 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5894186690486248506361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G021082P08AtanDown * q11EdgeS005G021082P08AtanDown) = N3.frac (5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P08AtanDown ^ 2) = (q11EdgeS005G021082P08AtanDown * q11EdgeS005G021082P08AtanDown) := pow_two q11EdgeS005G021082P08AtanDown
  have hBridge8 : (q11EdgeS005G021082P08AtanDown ^ 2) = N3.frac (5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P08AtanDown ^ 2)) = N3.frac (-5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P08AtanH3 = N3.frac (8908061627841390799433509195143001802368844514319) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d5bd3a3089a9206c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P08AtanH4 = N3.frac (3271498323725853993884735) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_aad48d85ed69c871
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5894186690486248506361 : Int) * (3271498323725853993884735 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-19282821877653000993112958184142768821748299335 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P08AtanDown ^ 2)) * q11EdgeS005G021082P08AtanH4) = N3.frac (-19282821877653000993112958184142768821748299335) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-19282821877653000993112958184142768821748299335 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8908061627841390799433509195143001802368844514319 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G021082P08AtanDown ^ 2)) * q11EdgeS005G021082P08AtanH4)) = N3.frac (8908061627841390799433509195143001802368844514319) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8908061627841390799433509195143001802368844514319 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8908061627841390799433509195143001802368844514319 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G021082P08AtanDown ^ 2)) * q11EdgeS005G021082P08AtanH4)) = q11EdgeS005G021082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P08AtanDown ^ 2) 3 2 q11EdgeS005G021082P08AtanH4 q11EdgeS005G021082P08AtanH3 q11EdgeS005G021082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5a8e9030c0b962d7 : q11EdgeS005G021082P08AtanH2 = N3.frac (18869111981879172865058047930397704926988276582310399802056521837236232717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G021082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P08AtanH2_exact : hsum (-q11EdgeS005G021082P08AtanDown ^ 2) 2 4 = q11EdgeS005G021082P08AtanH2 := by
  have hBridge1 : q11EdgeS005G021082P08AtanDown = N3.frac (76773606731) (549755813888) := by simp only [q11EdgeS005G021082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76773606731 : Int) * (76773606731 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5894186690486248506361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G021082P08AtanDown * q11EdgeS005G021082P08AtanDown) = N3.frac (5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P08AtanDown ^ 2) = (q11EdgeS005G021082P08AtanDown * q11EdgeS005G021082P08AtanDown) := pow_two q11EdgeS005G021082P08AtanDown
  have hBridge8 : (q11EdgeS005G021082P08AtanDown ^ 2) = N3.frac (5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P08AtanDown ^ 2)) = N3.frac (-5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P08AtanH2 = N3.frac (18869111981879172865058047930397704926988276582310399802056521837236232717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5a8e9030c0b962d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P08AtanH3 = N3.frac (8908061627841390799433509195143001802368844514319) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d5bd3a3089a9206c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5894186690486248506361 : Int) * (8908061627841390799433509195143001802368844514319 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-52505778284853990742219063966841925441239497709182345770799062227083159 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P08AtanDown ^ 2)) * q11EdgeS005G021082P08AtanH3) = N3.frac (-52505778284853990742219063966841925441239497709182345770799062227083159) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-52505778284853990742219063966841925441239497709182345770799062227083159 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18869111981879172865058047930397704926988276582310399802056521837236232717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G021082P08AtanDown ^ 2)) * q11EdgeS005G021082P08AtanH3)) = N3.frac (18869111981879172865058047930397704926988276582310399802056521837236232717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18869111981879172865058047930397704926988276582310399802056521837236232717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18869111981879172865058047930397704926988276582310399802056521837236232717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G021082P08AtanDown ^ 2)) * q11EdgeS005G021082P08AtanH3)) = q11EdgeS005G021082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P08AtanDown ^ 2) 2 3 q11EdgeS005G021082P08AtanH3 q11EdgeS005G021082P08AtanH2 q11EdgeS005G021082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f02855cdc63cdefd : q11EdgeS005G021082P08AtanH1 = N3.frac (9525754691016406716398682829889818158954250841299361381401337957622696520358635522107959127358043) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G021082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P08AtanH1_exact : hsum (-q11EdgeS005G021082P08AtanDown ^ 2) 1 5 = q11EdgeS005G021082P08AtanH1 := by
  have hBridge1 : q11EdgeS005G021082P08AtanDown = N3.frac (76773606731) (549755813888) := by simp only [q11EdgeS005G021082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76773606731 : Int) * (76773606731 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5894186690486248506361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G021082P08AtanDown * q11EdgeS005G021082P08AtanDown) = N3.frac (5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P08AtanDown ^ 2) = (q11EdgeS005G021082P08AtanDown * q11EdgeS005G021082P08AtanDown) := pow_two q11EdgeS005G021082P08AtanDown
  have hBridge8 : (q11EdgeS005G021082P08AtanDown ^ 2) = N3.frac (5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P08AtanDown ^ 2)) = N3.frac (-5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P08AtanH1 = N3.frac (9525754691016406716398682829889818158954250841299361381401337957622696520358635522107959127358043) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f02855cdc63cdefd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P08AtanH2 = N3.frac (18869111981879172865058047930397704926988276582310399802056521837236232717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5a8e9030c0b962d7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5894186690486248506361 : Int) * (18869111981879172865058047930397704926988276582310399802056521837236232717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-111218068704886819406981508492340795600919952926943108008166171418958883065738834440951850812837 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P08AtanDown ^ 2)) * q11EdgeS005G021082P08AtanH2) = N3.frac (-111218068704886819406981508492340795600919952926943108008166171418958883065738834440951850812837) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-111218068704886819406981508492340795600919952926943108008166171418958883065738834440951850812837 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9525754691016406716398682829889818158954250841299361381401337957622696520358635522107959127358043 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G021082P08AtanDown ^ 2)) * q11EdgeS005G021082P08AtanH2)) = N3.frac (9525754691016406716398682829889818158954250841299361381401337957622696520358635522107959127358043) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9525754691016406716398682829889818158954250841299361381401337957622696520358635522107959127358043 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9525754691016406716398682829889818158954250841299361381401337957622696520358635522107959127358043 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G021082P08AtanDown ^ 2)) * q11EdgeS005G021082P08AtanH2)) = q11EdgeS005G021082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P08AtanDown ^ 2) 1 4 q11EdgeS005G021082P08AtanH2 q11EdgeS005G021082P08AtanH1 q11EdgeS005G021082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_61b77e20b8ac351f : q11EdgeS005G021082P08AtanH0 = N3.frac (8681642317595813859085108194707585549004432830264716055575144223463350211948033231168840172701068108070362267749629504637) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G021082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P08AtanH0_exact : hsum (-q11EdgeS005G021082P08AtanDown ^ 2) 0 6 = q11EdgeS005G021082P08AtanH0 := by
  have hBridge1 : q11EdgeS005G021082P08AtanDown = N3.frac (76773606731) (549755813888) := by simp only [q11EdgeS005G021082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76773606731 : Int) * (76773606731 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5894186690486248506361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G021082P08AtanDown * q11EdgeS005G021082P08AtanDown) = N3.frac (5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P08AtanDown ^ 2) = (q11EdgeS005G021082P08AtanDown * q11EdgeS005G021082P08AtanDown) := pow_two q11EdgeS005G021082P08AtanDown
  have hBridge8 : (q11EdgeS005G021082P08AtanDown ^ 2) = N3.frac (5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P08AtanDown ^ 2)) = N3.frac (-5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P08AtanH0 = N3.frac (8681642317595813859085108194707585549004432830264716055575144223463350211948033231168840172701068108070362267749629504637) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_61b77e20b8ac351f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P08AtanH1 = N3.frac (9525754691016406716398682829889818158954250841299361381401337957622696520358635522107959127358043) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f02855cdc63cdefd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5894186690486248506361 : Int) * (9525754691016406716398682829889818158954250841299361381401337957622696520358635522107959127358043 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-56146576516625851029891737900262248410050150353701397509069321862181048099188194018387511982210784434915555380810011523 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P08AtanDown ^ 2)) * q11EdgeS005G021082P08AtanH1) = N3.frac (-56146576516625851029891737900262248410050150353701397509069321862181048099188194018387511982210784434915555380810011523) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-56146576516625851029891737900262248410050150353701397509069321862181048099188194018387511982210784434915555380810011523 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8681642317595813859085108194707585549004432830264716055575144223463350211948033231168840172701068108070362267749629504637 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G021082P08AtanDown ^ 2)) * q11EdgeS005G021082P08AtanH1)) = N3.frac (8681642317595813859085108194707585549004432830264716055575144223463350211948033231168840172701068108070362267749629504637) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8681642317595813859085108194707585549004432830264716055575144223463350211948033231168840172701068108070362267749629504637 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8681642317595813859085108194707585549004432830264716055575144223463350211948033231168840172701068108070362267749629504637 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G021082P08AtanDown ^ 2)) * q11EdgeS005G021082P08AtanH1)) = q11EdgeS005G021082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P08AtanDown ^ 2) 0 5 q11EdgeS005G021082P08AtanH1 q11EdgeS005G021082P08AtanH0 q11EdgeS005G021082P08AtanH1_exact hBridge33
theorem q11EdgeS005G021082P08AtanP0_exact : (q11EdgeS005G021082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G021082P08AtanP0 := by
  have hBridge1 : q11EdgeS005G021082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G021082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_90b39f9b11b04b97 : q11EdgeS005G021082P08AtanP1 = N3.frac (5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G021082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P08AtanP1_exact : (q11EdgeS005G021082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G021082P08AtanP1 := by
  have hBridge1 : q11EdgeS005G021082P08AtanP1 = N3.frac (5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_90b39f9b11b04b97
  have hBridge2 : q11EdgeS005G021082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P08AtanDown = N3.frac (76773606731) (549755813888) := by simp only [q11EdgeS005G021082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76773606731 : Int) * (76773606731 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5894186690486248506361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G021082P08AtanDown * q11EdgeS005G021082P08AtanDown) = N3.frac (5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P08AtanDown ^ 2) = (q11EdgeS005G021082P08AtanDown * q11EdgeS005G021082P08AtanDown) := pow_two q11EdgeS005G021082P08AtanDown
  have hBridge10 : (q11EdgeS005G021082P08AtanDown ^ 2) = N3.frac (5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5894186690486248506361 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5894186690486248506361 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P08AtanP0 * (q11EdgeS005G021082P08AtanDown ^ 2)) = N3.frac (5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5894186690486248506361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (5894186690486248506361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P08AtanP0 * (q11EdgeS005G021082P08AtanDown ^ 2)) = q11EdgeS005G021082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P08AtanDown ^ 2) 0 q11EdgeS005G021082P08AtanP0 q11EdgeS005G021082P08AtanP1 q11EdgeS005G021082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1c43a7da55f665a4 : q11EdgeS005G021082P08AtanP2 = N3.frac (34741436742305235048687210680118303457462321) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G021082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P08AtanP2_exact : (q11EdgeS005G021082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G021082P08AtanP2 := by
  have hBridge1 : q11EdgeS005G021082P08AtanP2 = N3.frac (34741436742305235048687210680118303457462321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1c43a7da55f665a4
  have hBridge2 : q11EdgeS005G021082P08AtanP1 = N3.frac (5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_90b39f9b11b04b97
  have hBridge3 : q11EdgeS005G021082P08AtanDown = N3.frac (76773606731) (549755813888) := by simp only [q11EdgeS005G021082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76773606731 : Int) * (76773606731 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5894186690486248506361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G021082P08AtanDown * q11EdgeS005G021082P08AtanDown) = N3.frac (5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P08AtanDown ^ 2) = (q11EdgeS005G021082P08AtanDown * q11EdgeS005G021082P08AtanDown) := pow_two q11EdgeS005G021082P08AtanDown
  have hBridge10 : (q11EdgeS005G021082P08AtanDown ^ 2) = N3.frac (5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5894186690486248506361 : Int) * (5894186690486248506361 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (34741436742305235048687210680118303457462321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P08AtanP1 * (q11EdgeS005G021082P08AtanDown ^ 2)) = N3.frac (34741436742305235048687210680118303457462321) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34741436742305235048687210680118303457462321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (34741436742305235048687210680118303457462321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P08AtanP1 * (q11EdgeS005G021082P08AtanDown ^ 2)) = q11EdgeS005G021082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P08AtanDown ^ 2) 1 q11EdgeS005G021082P08AtanP1 q11EdgeS005G021082P08AtanP2 q11EdgeS005G021082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7b07a987242a1d44 : q11EdgeS005G021082P08AtanP3 = N3.frac (204772514054865448066074745366354335171446245629675885685686323881) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G021082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P08AtanP3_exact : (q11EdgeS005G021082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G021082P08AtanP3 := by
  have hBridge1 : q11EdgeS005G021082P08AtanP3 = N3.frac (204772514054865448066074745366354335171446245629675885685686323881) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7b07a987242a1d44
  have hBridge2 : q11EdgeS005G021082P08AtanP2 = N3.frac (34741436742305235048687210680118303457462321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1c43a7da55f665a4
  have hBridge3 : q11EdgeS005G021082P08AtanDown = N3.frac (76773606731) (549755813888) := by simp only [q11EdgeS005G021082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76773606731 : Int) * (76773606731 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5894186690486248506361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G021082P08AtanDown * q11EdgeS005G021082P08AtanDown) = N3.frac (5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P08AtanDown ^ 2) = (q11EdgeS005G021082P08AtanDown * q11EdgeS005G021082P08AtanDown) := pow_two q11EdgeS005G021082P08AtanDown
  have hBridge10 : (q11EdgeS005G021082P08AtanDown ^ 2) = N3.frac (5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34741436742305235048687210680118303457462321 : Int) * (5894186690486248506361 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (204772514054865448066074745366354335171446245629675885685686323881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P08AtanP2 * (q11EdgeS005G021082P08AtanDown ^ 2)) = N3.frac (204772514054865448066074745366354335171446245629675885685686323881) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (204772514054865448066074745366354335171446245629675885685686323881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (204772514054865448066074745366354335171446245629675885685686323881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P08AtanP2 * (q11EdgeS005G021082P08AtanDown ^ 2)) = q11EdgeS005G021082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P08AtanDown ^ 2) 2 q11EdgeS005G021082P08AtanP2 q11EdgeS005G021082P08AtanP3 q11EdgeS005G021082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c8fc6a75fbd366e8 : q11EdgeS005G021082P08AtanP4 = N3.frac (1206967426919596182834909208410460757161910530261899180216164877085624099194301134707041) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G021082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P08AtanP4_exact : (q11EdgeS005G021082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G021082P08AtanP4 := by
  have hBridge1 : q11EdgeS005G021082P08AtanP4 = N3.frac (1206967426919596182834909208410460757161910530261899180216164877085624099194301134707041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c8fc6a75fbd366e8
  have hBridge2 : q11EdgeS005G021082P08AtanP3 = N3.frac (204772514054865448066074745366354335171446245629675885685686323881) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7b07a987242a1d44
  have hBridge3 : q11EdgeS005G021082P08AtanDown = N3.frac (76773606731) (549755813888) := by simp only [q11EdgeS005G021082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76773606731 : Int) * (76773606731 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5894186690486248506361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G021082P08AtanDown * q11EdgeS005G021082P08AtanDown) = N3.frac (5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P08AtanDown ^ 2) = (q11EdgeS005G021082P08AtanDown * q11EdgeS005G021082P08AtanDown) := pow_two q11EdgeS005G021082P08AtanDown
  have hBridge10 : (q11EdgeS005G021082P08AtanDown ^ 2) = N3.frac (5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (204772514054865448066074745366354335171446245629675885685686323881 : Int) * (5894186690486248506361 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1206967426919596182834909208410460757161910530261899180216164877085624099194301134707041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P08AtanP3 * (q11EdgeS005G021082P08AtanDown ^ 2)) = N3.frac (1206967426919596182834909208410460757161910530261899180216164877085624099194301134707041) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1206967426919596182834909208410460757161910530261899180216164877085624099194301134707041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1206967426919596182834909208410460757161910530261899180216164877085624099194301134707041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P08AtanP3 * (q11EdgeS005G021082P08AtanDown ^ 2)) = q11EdgeS005G021082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P08AtanDown ^ 2) 3 q11EdgeS005G021082P08AtanP3 q11EdgeS005G021082P08AtanP4 q11EdgeS005G021082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e99489346d029006 : q11EdgeS005G021082P08AtanP5 = N3.frac (7114091343599917629606361390716125520869686624618312490932996307890852088404883344980873141758836143559987801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G021082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P08AtanP5_exact : (q11EdgeS005G021082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G021082P08AtanP5 := by
  have hBridge1 : q11EdgeS005G021082P08AtanP5 = N3.frac (7114091343599917629606361390716125520869686624618312490932996307890852088404883344980873141758836143559987801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e99489346d029006
  have hBridge2 : q11EdgeS005G021082P08AtanP4 = N3.frac (1206967426919596182834909208410460757161910530261899180216164877085624099194301134707041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c8fc6a75fbd366e8
  have hBridge3 : q11EdgeS005G021082P08AtanDown = N3.frac (76773606731) (549755813888) := by simp only [q11EdgeS005G021082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76773606731 : Int) * (76773606731 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5894186690486248506361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G021082P08AtanDown * q11EdgeS005G021082P08AtanDown) = N3.frac (5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P08AtanDown ^ 2) = (q11EdgeS005G021082P08AtanDown * q11EdgeS005G021082P08AtanDown) := pow_two q11EdgeS005G021082P08AtanDown
  have hBridge10 : (q11EdgeS005G021082P08AtanDown ^ 2) = N3.frac (5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1206967426919596182834909208410460757161910530261899180216164877085624099194301134707041 : Int) * (5894186690486248506361 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (7114091343599917629606361390716125520869686624618312490932996307890852088404883344980873141758836143559987801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P08AtanP4 * (q11EdgeS005G021082P08AtanDown ^ 2)) = N3.frac (7114091343599917629606361390716125520869686624618312490932996307890852088404883344980873141758836143559987801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7114091343599917629606361390716125520869686624618312490932996307890852088404883344980873141758836143559987801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (7114091343599917629606361390716125520869686624618312490932996307890852088404883344980873141758836143559987801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P08AtanP4 * (q11EdgeS005G021082P08AtanDown ^ 2)) = q11EdgeS005G021082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P08AtanDown ^ 2) 4 q11EdgeS005G021082P08AtanP4 q11EdgeS005G021082P08AtanP5 q11EdgeS005G021082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_036792fcbecc0c2a : q11EdgeS005G021082P08AtanP6 = N3.frac (41931782512350067467463344832647601472099118893976162069260806660233921162277021249191392830248810238556064804496354127439630902161) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G021082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P08AtanP6_exact : (q11EdgeS005G021082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G021082P08AtanP6 := by
  have hBridge1 : q11EdgeS005G021082P08AtanP6 = N3.frac (41931782512350067467463344832647601472099118893976162069260806660233921162277021249191392830248810238556064804496354127439630902161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_036792fcbecc0c2a
  have hBridge2 : q11EdgeS005G021082P08AtanP5 = N3.frac (7114091343599917629606361390716125520869686624618312490932996307890852088404883344980873141758836143559987801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e99489346d029006
  have hBridge3 : q11EdgeS005G021082P08AtanDown = N3.frac (76773606731) (549755813888) := by simp only [q11EdgeS005G021082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76773606731 : Int) * (76773606731 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5894186690486248506361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G021082P08AtanDown * q11EdgeS005G021082P08AtanDown) = N3.frac (5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P08AtanDown ^ 2) = (q11EdgeS005G021082P08AtanDown * q11EdgeS005G021082P08AtanDown) := pow_two q11EdgeS005G021082P08AtanDown
  have hBridge10 : (q11EdgeS005G021082P08AtanDown ^ 2) = N3.frac (5894186690486248506361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7114091343599917629606361390716125520869686624618312490932996307890852088404883344980873141758836143559987801 : Int) * (5894186690486248506361 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (41931782512350067467463344832647601472099118893976162069260806660233921162277021249191392830248810238556064804496354127439630902161 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P08AtanP5 * (q11EdgeS005G021082P08AtanDown ^ 2)) = N3.frac (41931782512350067467463344832647601472099118893976162069260806660233921162277021249191392830248810238556064804496354127439630902161) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41931782512350067467463344832647601472099118893976162069260806660233921162277021249191392830248810238556064804496354127439630902161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (41931782512350067467463344832647601472099118893976162069260806660233921162277021249191392830248810238556064804496354127439630902161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P08AtanP5 * (q11EdgeS005G021082P08AtanDown ^ 2)) = q11EdgeS005G021082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P08AtanDown ^ 2) 5 q11EdgeS005G021082P08AtanP5 q11EdgeS005G021082P08AtanP6 q11EdgeS005G021082P08AtanP5_exact hBridge19
def q11EdgeS005G021082P08AtanSeries : QI := ⟨((2618766922961952595324512285053783984312093934190577329202291237557956219261793847444938218581731231930179182291791466073572509791730527738772317690801684269 : Rat) / (45045 * 2 ^ 507)), ((2618766923001427452018539925386097064975442787821820665917322667761505953154488412275791470344232646124593435861855005078355838952416908048393280195334504659 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G021082P08AtanShifted : QI := ⟨((1407998996749970561252951758923396700887849908116917275755438247979033117861500321251229412597390252584789848748514054495122759040586276415868936742242331228064649157899677 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1407998996753735176952042833386639836303098407248847058127237340867573671444007049124971250686423344182917024741250159856862644901845899091253750717923142590698464874760803 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G021082P08AtanPositive : QI := ⟨((1419317040655993452195048063569585561271295246795577570521173587681329789760180164328227717538660561027858954994815891706886038625953428961371221447435126958066784115979677 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1419317040659758067903138764493563664370549124949333476172489199183396335374075738617734347306102378536918559045951676802443166350404332361768864483242244932644397655427683 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G021082P08AtanValue : QI := ⟨((-867011312367 : Rat) / 1099511627776), ((-216752828091 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_759ff554cfee5363 : q11EdgeS005G021082P08AtanSeries.lo = N3.frac (2618766922961952595324512285053783984312093934190577329202291237557956219261793847444938218581731231930179182291791466073572509791730527738772317690801684269) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G021082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f211e0f3d2481c02 : q11EdgeS005G021082P08AtanSeries.hi = N3.frac (2618766923001427452018539925386097064975442787821820665917322667761505953154488412275791470344232646124593435861855005078355838952416908048393280195334504659) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G021082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P08AtanSeries_exact : atser q11EdgeS005G021082P08AtanRatio = q11EdgeS005G021082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G021082P08AtanRatio q11EdgeS005G021082P08AtanDown q11EdgeS005G021082P08AtanUp q11EdgeS005G021082P08AtanH0 q11EdgeS005G021082P08AtanP6 q11EdgeS005G021082P08AtanSeries
    q11EdgeS005G021082P08AtanDown_exact q11EdgeS005G021082P08AtanUp_exact q11EdgeS005G021082P08AtanH0_exact q11EdgeS005G021082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P08AtanDown = N3.frac (76773606731) (549755813888) := by simp only [q11EdgeS005G021082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G021082P08AtanUp = N3.frac (153547213463) (1099511627776) := by simp only [q11EdgeS005G021082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G021082P08AtanH0 = N3.frac (8681642317595813859085108194707585549004432830264716055575144223463350211948033231168840172701068108070362267749629504637) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_61b77e20b8ac351f
  have hBridge7 : q11EdgeS005G021082P08AtanP6 = N3.frac (41931782512350067467463344832647601472099118893976162069260806660233921162277021249191392830248810238556064804496354127439630902161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_036792fcbecc0c2a
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (76773606731 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G021082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (76773606731 : Int) * (8681642317595813859085108194707585549004432830264716055575144223463350211948033231168840172701068108070362267749629504637 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (666520993070308414629279547999065548481805054686448585076107662630781631963823800698675746880345924952640200020911379959955378911647 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G021082P08AtanDown * q11EdgeS005G021082P08AtanH0) = N3.frac (666520993070308414629279547999065548481805054686448585076107662630781631963823800698675746880345924952640200020911379959955378911647) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (76773606731 : Int) * (41931782512350067467463344832647601472099118893976162069260806660233921162277021249191392830248810238556064804496354127439630902161 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3219254180132987230348347974339527964929354423017737551594148354404624599778714461863550344899655198135549612595353492303358878826303352045691 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G021082P08AtanDown * q11EdgeS005G021082P08AtanP6) = N3.frac (3219254180132987230348347974339527964929354423017737551594148354404624599778714461863550344899655198135549612595353492303358878826303352045691) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3219254180132987230348347974339527964929354423017737551594148354404624599778714461863550344899655198135549612595353492303358878826303352045691 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (3219254180132987230348347974339527964929354423017737551594148354404624599778714461863550344899655198135549612595353492303358878826303352045691 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G021082P08AtanDown * q11EdgeS005G021082P08AtanP6) / (13 : Rat)) = N3.frac (3219254180132987230348347974339527964929354423017737551594148354404624599778714461863550344899655198135549612595353492303358878826303352045691) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((666520993070308414629279547999065548481805054686448585076107662630781631963823800698675746880345924952640200020911379959955378911647 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (3219254180132987230348347974339527964929354423017737551594148354404624599778714461863550344899655198135549612595353492303358878826303352045691 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2618766922961952595324512285053783984312093934190577329202291237557956219261793847444938218581731231930179182291791466073572509791730527738772317690801684269 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G021082P08AtanDown * q11EdgeS005G021082P08AtanH0) - ((q11EdgeS005G021082P08AtanDown * q11EdgeS005G021082P08AtanP6) / (13 : Rat))) = N3.frac (2618766922961952595324512285053783984312093934190577329202291237557956219261793847444938218581731231930179182291791466073572509791730527738772317690801684269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((666520993070308414629279547999065548481805054686448585076107662630781631963823800698675746880345924952640200020911379959955378911647 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (3219254180132987230348347974339527964929354423017737551594148354404624599778714461863550344899655198135549612595353492303358878826303352045691 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2618766922984262026792833886560098035774266862987537755353804158790503667357817895921404709802445635820333792814870824888858309493392804769038599920478322899 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G021082P08AtanDown * q11EdgeS005G021082P08AtanH0) + ((q11EdgeS005G021082P08AtanDown * q11EdgeS005G021082P08AtanP6) / (13 : Rat))) = N3.frac (2618766922984262026792833886560098035774266862987537755353804158790503667357817895921404709802445635820333792814870824888858309493392804769038599920478322899) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((153547213463 : Int) * 549755813888 - (76773606731 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G021082P08AtanUp - q11EdgeS005G021082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2618766922984262026792833886560098035774266862987537755353804158790503667357817895921404709802445635820333792814870824888858309493392804769038599920478322899 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2618766923001427452018539925386097064975442787821820665917322667761505953154488412275791470344232646124593435861855005078355838952416908048393280195334504659 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G021082P08AtanDown * q11EdgeS005G021082P08AtanH0) + ((q11EdgeS005G021082P08AtanDown * q11EdgeS005G021082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G021082P08AtanUp - q11EdgeS005G021082P08AtanDown)) = N3.frac (2618766923001427452018539925386097064975442787821820665917322667761505953154488412275791470344232646124593435861855005078355838952416908048393280195334504659) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G021082P08AtanSeries.lo = N3.frac (2618766922961952595324512285053783984312093934190577329202291237557956219261793847444938218581731231930179182291791466073572509791730527738772317690801684269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_759ff554cfee5363
  have hBridge52 : q11EdgeS005G021082P08AtanSeries.hi = N3.frac (2618766923001427452018539925386097064975442787821820665917322667761505953154488412275791470344232646124593435861855005078355838952416908048393280195334504659) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f211e0f3d2481c02
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2618766922961952595324512285053783984312093934190577329202291237557956219261793847444938218581731231930179182291791466073572509791730527738772317690801684269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2618766922961952595324512285053783984312093934190577329202291237557956219261793847444938218581731231930179182291791466073572509791730527738772317690801684269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G021082P08AtanDown * q11EdgeS005G021082P08AtanH0) - ((q11EdgeS005G021082P08AtanDown * q11EdgeS005G021082P08AtanP6) / (13 : Rat))) = q11EdgeS005G021082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2618766923001427452018539925386097064975442787821820665917322667761505953154488412275791470344232646124593435861855005078355838952416908048393280195334504659 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2618766923001427452018539925386097064975442787821820665917322667761505953154488412275791470344232646124593435861855005078355838952416908048393280195334504659 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G021082P08AtanDown * q11EdgeS005G021082P08AtanH0) + ((q11EdgeS005G021082P08AtanDown * q11EdgeS005G021082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G021082P08AtanUp - q11EdgeS005G021082P08AtanDown)) = q11EdgeS005G021082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6a2168feedc4fb04 : q11EdgeS005G021082P08AtanShifted.lo = N3.frac (1407998996749970561252951758923396700887849908116917275755438247979033117861500321251229412597390252584789848748514054495122759040586276415868936742242331228064649157899677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G021082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_97024e53e829fef0 : q11EdgeS005G021082P08AtanShifted.hi = N3.frac (1407998996753735176952042833386639836303098407248847058127237340867573671444007049124971250686423344182917024741250159856862644901845899091253750717923142590698464874760803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G021082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P08AtanShifted_exact : atanS q11EdgeS005G021082P08AtanReduced = q11EdgeS005G021082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G021082P08AtanReduced q11EdgeS005G021082P08AtanRatio q11EdgeS005G021082P08AtanIndex q11EdgeS005G021082P08AtanSeries q11EdgeS005G021082P08AtanShifted
    q11EdgeS005G021082P08AtanIndex_exact q11EdgeS005G021082P08AtanRatio_exact q11EdgeS005G021082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G021082P08AtanSeries.lo = N3.frac (2618766922961952595324512285053783984312093934190577329202291237557956219261793847444938218581731231930179182291791466073572509791730527738772317690801684269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_759ff554cfee5363
  have hBridge9 : q11EdgeS005G021082P08AtanSeries.hi = N3.frac (2618766923001427452018539925386097064975442787821820665917322667761505953154488412275791470344232646124593435861855005078355838952416908048393280195334504659) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f211e0f3d2481c02
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (2618766922961952595324512285053783984312093934190577329202291237557956219261793847444938218581731231930179182291791466073572509791730527738772317690801684269 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1407998996749970561252951758923396700887849908116917275755438247979033117861500321251229412597390252584789848748514054495122759040586276415868936742242331228064649157899677 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G021082P08AtanSeries.lo) = N3.frac (1407998996749970561252951758923396700887849908116917275755438247979033117861500321251229412597390252584789848748514054495122759040586276415868936742242331228064649157899677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (2618766923001427452018539925386097064975442787821820665917322667761505953154488412275791470344232646124593435861855005078355838952416908048393280195334504659 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1407998996753735176952042833386639836303098407248847058127237340867573671444007049124971250686423344182917024741250159856862644901845899091253750717923142590698464874760803 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G021082P08AtanSeries.hi) = N3.frac (1407998996753735176952042833386639836303098407248847058127237340867573671444007049124971250686423344182917024741250159856862644901845899091253750717923142590698464874760803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G021082P08AtanShifted.lo = N3.frac (1407998996749970561252951758923396700887849908116917275755438247979033117861500321251229412597390252584789848748514054495122759040586276415868936742242331228064649157899677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6a2168feedc4fb04
  have hBridge21 : q11EdgeS005G021082P08AtanShifted.hi = N3.frac (1407998996753735176952042833386639836303098407248847058127237340867573671444007049124971250686423344182917024741250159856862644901845899091253750717923142590698464874760803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_97024e53e829fef0
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1407998996749970561252951758923396700887849908116917275755438247979033117861500321251229412597390252584789848748514054495122759040586276415868936742242331228064649157899677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1407998996749970561252951758923396700887849908116917275755438247979033117861500321251229412597390252584789848748514054495122759040586276415868936742242331228064649157899677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G021082P08AtanSeries.lo) = q11EdgeS005G021082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1407998996753735176952042833386639836303098407248847058127237340867573671444007049124971250686423344182917024741250159856862644901845899091253750717923142590698464874760803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1407998996753735176952042833386639836303098407248847058127237340867573671444007049124971250686423344182917024741250159856862644901845899091253750717923142590698464874760803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G021082P08AtanSeries.hi) = q11EdgeS005G021082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G021082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_070041e2225e59b8 : q11EdgeS005G021082P08AtanPositive.lo = N3.frac (1419317040655993452195048063569585561271295246795577570521173587681329789760180164328227717538660561027858954994815891706886038625953428961371221447435126958066784115979677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G021082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_90e924d37b2e2c86 : q11EdgeS005G021082P08AtanPositive.hi = N3.frac (1419317040659758067903138764493563664370549124949333476172489199183396335374075738617734347306102378536918559045951676802443166350404332361768864483242244932644397655427683) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G021082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P08AtanPositive_exact : atanP q11EdgeS005G021082P08AtanMagnitude = q11EdgeS005G021082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G021082P08AtanMagnitude q11EdgeS005G021082P08AtanReduced q11EdgeS005G021082P08AtanShifted q11EdgeS005G021082P08AtanPositive
    q11EdgeS005G021082P08AtanReduced_exact q11EdgeS005G021082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P08AtanMagnitude = N3.frac (23607721423284195317089) (23459739352850000000000) := by simp only [q11EdgeS005G021082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 23459739352850000000000 < (23607721423284195317089 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G021082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G021082P08AtanShifted.lo = N3.frac (1407998996749970561252951758923396700887849908116917275755438247979033117861500321251229412597390252584789848748514054495122759040586276415868936742242331228064649157899677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6a2168feedc4fb04
  have hBridge24 : q11EdgeS005G021082P08AtanShifted.hi = N3.frac (1407998996753735176952042833386639836303098407248847058127237340867573671444007049124971250686423344182917024741250159856862644901845899091253750717923142590698464874760803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_97024e53e829fef0
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1407998996753735176952042833386639836303098407248847058127237340867573671444007049124971250686423344182917024741250159856862644901845899091253750717923142590698464874760803 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1419317040655993452195048063569585561271295246795577570521173587681329789760180164328227717538660561027858954994815891706886038625953428961371221447435126958066784115979677 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G021082P08AtanShifted.hi) = N3.frac (1419317040655993452195048063569585561271295246795577570521173587681329789760180164328227717538660561027858954994815891706886038625953428961371221447435126958066784115979677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1407998996749970561252951758923396700887849908116917275755438247979033117861500321251229412597390252584789848748514054495122759040586276415868936742242331228064649157899677 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1419317040659758067903138764493563664370549124949333476172489199183396335374075738617734347306102378536918559045951676802443166350404332361768864483242244932644397655427683 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G021082P08AtanShifted.lo) = N3.frac (1419317040659758067903138764493563664370549124949333476172489199183396335374075738617734347306102378536918559045951676802443166350404332361768864483242244932644397655427683) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G021082P08AtanPositive.lo = N3.frac (1419317040655993452195048063569585561271295246795577570521173587681329789760180164328227717538660561027858954994815891706886038625953428961371221447435126958066784115979677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_070041e2225e59b8
  have hBridge46 : q11EdgeS005G021082P08AtanPositive.hi = N3.frac (1419317040659758067903138764493563664370549124949333476172489199183396335374075738617734347306102378536918559045951676802443166350404332361768864483242244932644397655427683) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_90e924d37b2e2c86
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (1419317040655993452195048063569585561271295246795577570521173587681329789760180164328227717538660561027858954994815891706886038625953428961371221447435126958066784115979677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1419317040655993452195048063569585561271295246795577570521173587681329789760180164328227717538660561027858954994815891706886038625953428961371221447435126958066784115979677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G021082P08AtanShifted.hi) = q11EdgeS005G021082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1419317040659758067903138764493563664370549124949333476172489199183396335374075738617734347306102378536918559045951676802443166350404332361768864483242244932644397655427683 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1419317040659758067903138764493563664370549124949333476172489199183396335374075738617734347306102378536918559045951676802443166350404332361768864483242244932644397655427683 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G021082P08AtanShifted.lo) = q11EdgeS005G021082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G021082P08AtanValue_exact : atanI q11EdgeS005G021082P08AtanArgument = q11EdgeS005G021082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G021082P08AtanArgument q11EdgeS005G021082P08AtanMagnitude q11EdgeS005G021082P08AtanPositive q11EdgeS005G021082P08AtanValue
    q11EdgeS005G021082P08AtanMagnitude_exact q11EdgeS005G021082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P08AtanArgument = N3.frac (-23607721423284195317089) (23459739352850000000000) := by simp only [q11EdgeS005G021082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-23607721423284195317089 : Int) * 1 < (0 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G021082P08AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082P08AtanPositive.lo = N3.frac (1419317040655993452195048063569585561271295246795577570521173587681329789760180164328227717538660561027858954994815891706886038625953428961371221447435126958066784115979677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_070041e2225e59b8
  have hBridge10 : q11EdgeS005G021082P08AtanPositive.hi = N3.frac (1419317040659758067903138764493563664370549124949333476172489199183396335374075738617734347306102378536918559045951676802443166350404332361768864483242244932644397655427683) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_90e924d37b2e2c86
  have hBridge11 : (-q11EdgeS005G021082P08AtanPositive.hi) = N3.frac (-1419317040659758067903138764493563664370549124949333476172489199183396335374075738617734347306102378536918559045951676802443166350404332361768864483242244932644397655427683) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1419317040659758067903138764493563664370549124949333476172489199183396335374075738617734347306102378536918559045951676802443166350404332361768864483242244932644397655427683) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-867011312367 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (-1419317040659758067903138764493563664370549124949333476172489199183396335374075738617734347306102378536918559045951676802443166350404332361768864483242244932644397655427683 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 894975196838802112219879404359551665616661767343488179772435558598788813289804286506462002643369499786216684885888658648232609553310702788738935168662853713670303217876992 rfl
  have hInt14 : (-1419317040659758067903138764493563664370549124949333476172489199183396335374075738617734347306102378536918559045951676802443166350404332361768864483242244932644397655427683 : Int) * 1099511627776 < ((-867011312367 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 904950095308191424581196400005672990286641955361710226505333724554169522391940895680023609036566446977231687752367486354333202471950619600020629348713146286329696782123007 rfl
  have hBridge15 : (rdn (-q11EdgeS005G021082P08AtanPositive.hi)) = N3.frac (-867011312367) 1099511627776 := root129_rdn_cert (-867011312367 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G021082P08AtanPositive.lo) = N3.frac (-1419317040655993452195048063569585561271295246795577570521173587681329789760180164328227717538660561027858954994815891706886038625953428961371221447435126958066784115979677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (1419317040655993452195048063569585561271295246795577570521173587681329789760180164328227717538660561027858954994815891706886038625953428961371221447435126958066784115979677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-867011312364 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (-1419317040655993452195048063569585561271295246795577570521173587681329789760180164328227717538660561027858954994815891706886038625953428961371221447435126958066784115979677 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1434363357698720464589679163670484413726975752784196845774912948100548233464083093677219876041560483529670951629113578553252579067734037985294344329010902521604168795291647 rfl
  have hInt19 : (-1419317040655993452195048063569585561271295246795577570521173587681329789760180164328227717538660561027858954994815891706886038625953428961371221447435126958066784115979677 : Int) * 1099511627776 ≤ (-867011312364 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 365561934448273072211396640694740242176327969921001560502856335052410102217662088509265735638375463233777421009142566449313232957527284403465220188365097478395831204708352 rfl
  have hBridge20 : (rup (-q11EdgeS005G021082P08AtanPositive.lo)) = N3.frac (-867011312364) 1099511627776 := root129_rup_cert (-867011312364 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G021082P08AtanValue.lo = N3.frac (-867011312367) (1099511627776) := by simp only [q11EdgeS005G021082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G021082P08AtanValue.hi = N3.frac (-216752828091) (274877906944) := by simp only [q11EdgeS005G021082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-867011312367 : Int) * 1099511627776 = (-867011312367 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G021082P08AtanPositive.hi)) = q11EdgeS005G021082P08AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-867011312364 : Int) * 274877906944 = (-216752828091 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G021082P08AtanPositive.lo)) = q11EdgeS005G021082P08AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G021082P08 : EV := ⟨⟨((-30874933855 : Rat) / 1099511627776), ((-15437466925 : Rat) / 549755813888)⟩, ⟨((135962588535 : Rat) / 549755813888), ((543850354143 : Rat) / 2199023255552)⟩, ⟨((-867011312367 : Rat) / 1099511627776), ((-216752828091 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G021082P08AtU_exact : edge q11EdgeS005G021082P08U q11EdgeS005G021082Y = q11EdgeS005G021082P08 := by
  refine q11Edge082_exact q11EdgeS005G021082P08U q11EdgeS005G021082Y q11EdgeS005G021082P08LogArgument q11EdgeS005G021082P08AtanArgument q11EdgeS005G021082P08LogValue q11EdgeS005G021082P08AtanValue q11EdgeS005G021082P08
    q11EdgeS005G021082P08LogArgument_exact q11EdgeS005G021082P08AtanArgument_exact q11EdgeS005G021082P08LogValue_exact q11EdgeS005G021082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P08U = N3.frac (-23607721423284195317089) (25989659636683470445000) := by simp only [q11EdgeS005G021082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-23607721423284195317089 : Int) * 1 < (0 : Int) * 25989659636683470445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G021082P08U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (5197931927336694089 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 5197931927336694089 ≤ (4691947870570000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G021082P08LogValue.lo = N3.frac (135962588535) (274877906944) := by simp only [q11EdgeS005G021082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G021082P08LogValue.hi = N3.frac (543850354143) (1099511627776) := by simp only [q11EdgeS005G021082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (135962588535 : Int) * (549755813888 : Int) = (135962588535 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P08LogValue.lo) = N3.frac (135962588535) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (543850354143 : Int) * (2199023255552 : Int) = (543850354143 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P08LogValue.hi) = N3.frac (543850354143) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G021082P08AtanValue.lo = N3.frac (-867011312367) (1099511627776) := by simp only [q11EdgeS005G021082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G021082P08AtanValue.hi = N3.frac (-216752828091) (274877906944) := by simp only [q11EdgeS005G021082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((543850354143 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1655172901409 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1655172901409) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (57151865944948094702109474160640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-23607721423284195317089 : Int) * (-1655172901409 : Int) * (57151865944948094702109474160640000 : Int) = (39074860763832708572560050889878401 : Int) * 25989659636683470445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P08LogValue.hi) - (1 : Rat))) = N3.frac (39074860763832708572560050889878401) (57151865944948094702109474160640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (4691947870570000000 : Int) * (-867011312367 : Int) * (44649895269490698986023026688 : Int) = (-31781030318909740283899921875 : Int) * 5197931927336694089 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G021082Y * q11EdgeS005G021082P08AtanValue.lo) = N3.frac (-31781030318909740283899921875) (44649895269490698986023026688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (57151865944948094702109474160640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (57151865944948094702109474160640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((39074860763832708572560050889878401 : Int) * 44649895269490698986023026688 + (-31781030318909740283899921875 : Int) * 57151865944948094702109474160640000) * (57151865944948094702109474160640000 : Int) = (-1604858044371758990831849110121599 : Int) * 57151865944948094702109474160640000 * 44649895269490698986023026688 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P08AtanValue.lo)) = N3.frac (-1604858044371758990831849110121599) (57151865944948094702109474160640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((135962588535 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-413793225353 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P08LogValue.lo) - (1 : Rat)) = N3.frac (-413793225353) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (14287966486237023675527368540160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-23607721423284195317089 : Int) * (-413793225353 : Int) * (14287966486237023675527368540160000 : Int) = (9768715190975882934207475868957417 : Int) * 25989659636683470445000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P08LogValue.lo) - (1 : Rat))) = N3.frac (9768715190975882934207475868957417) (14287966486237023675527368540160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (11162473817372674746505756672 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (4691947870570000000 : Int) * (-216752828091 : Int) * (11162473817372674746505756672 : Int) = (-7945257579699943188920859375 : Int) * 5197931927336694089 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G021082Y * q11EdgeS005G021082P08AtanValue.hi) = N3.frac (-7945257579699943188920859375) (11162473817372674746505756672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (14287966486237023675527368540160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (11162473817372674746505756672 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (14287966486237023675527368540160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((9768715190975882934207475868957417 : Int) * 11162473817372674746505756672 + (-7945257579699943188920859375 : Int) * 14287966486237023675527368540160000) * (14287966486237023675527368540160000 : Int) = (-401214511040044347611224131042583 : Int) * 14287966486237023675527368540160000 * 11162473817372674746505756672 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P08AtanValue.hi)) = N3.frac (-401214511040044347611224131042583) (14287966486237023675527368540160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (57151865944948094702109474160640000 : Nat) := by decide +kernel
  have hInt79 : (-30874933855 : Int) * 57151865944948094702109474160640000 ≤ (-1604858044371758990831849110121599 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-1604858044371758990831849110121599 : Int) * 1099511627776 < ((-30874933855 : Int)+1) * 57151865944948094702109474160640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P08AtanValue.lo))) = N3.frac (-30874933855) 1099511627776 := root129_rdn_cert (-30874933855 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (14287966486237023675527368540160000 : Nat) := by decide +kernel
  have hInt83 : ((-30874933850 : Int)-1) * 14287966486237023675527368540160000 < (-401214511040044347611224131042583 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-401214511040044347611224131042583 : Int) * 1099511627776 ≤ (-30874933850 : Int) * 14287966486237023675527368540160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P08AtanValue.hi))) = N3.frac (-30874933850) 1099511627776 := root129_rup_cert (-30874933850 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G021082P08.g.lo = N3.frac (-30874933855) (1099511627776) := by simp only [q11EdgeS005G021082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-30874933855 : Int) * 1099511627776 = (-30874933855 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P08AtanValue.lo))) = q11EdgeS005G021082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G021082P08.g.hi = N3.frac (-15437466925) (549755813888) := by simp only [q11EdgeS005G021082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-30874933850 : Int) * 549755813888 = (-15437466925 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P08AtanValue.hi))) = q11EdgeS005G021082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G021082P08.l.lo = N3.frac (135962588535) (549755813888) := by simp only [q11EdgeS005G021082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (135962588535 : Int) * 549755813888 = (135962588535 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P08LogValue.lo) = q11EdgeS005G021082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G021082P08.l.hi = N3.frac (543850354143) (2199023255552) := by simp only [q11EdgeS005G021082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (543850354143 : Int) * 2199023255552 = (543850354143 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P08LogValue.hi) = q11EdgeS005G021082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G021082P08.a.lo = N3.frac (-867011312367) (1099511627776) := by simp only [q11EdgeS005G021082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-867011312367 : Int) * 1099511627776 = (-867011312367 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G021082P08AtanValue.lo = q11EdgeS005G021082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G021082P08.a.hi = N3.frac (-216752828091) (274877906944) := by simp only [q11EdgeS005G021082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-216752828091 : Int) * 274877906944 = (-216752828091 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G021082P08AtanValue.hi = q11EdgeS005G021082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G021082P08_exact : edge (q11EdgeS005G021082X - pinnedEdge 8) q11EdgeS005G021082Y = q11EdgeS005G021082P08 := by
  rw [q11EdgeS005G021082P08U_exact]
  exact q11EdgeS005G021082P08AtU_exact

end Li2Lean.P0.Q11Data
end
