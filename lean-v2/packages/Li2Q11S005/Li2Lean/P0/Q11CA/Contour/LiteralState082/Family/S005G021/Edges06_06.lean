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

def q11EdgeS005G021082P06U : Rat := ((-17110306514113327705839 : Rat) / 25989659636683470445000)
def q11EdgeS005G021082P06LogArgument : Rat := ((843121959510567912566002778239402730914693921 : Rat) / 675462408030653980970098047889188498025000000)
def q11EdgeS005G021082P06AtanArgument : Rat := ((-17110306514113327705839 : Rat) / 23459739352850000000000)
theorem q11EdgeS005G021082P06U_exact : q11EdgeS005G021082X - pinnedEdge 6 = q11EdgeS005G021082P06U := by
  have hBridge1 : q11EdgeS005G021082X = N3.frac (8879353122570142739161) (25989659636683470445000) := by simp only [q11EdgeS005G021082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((8879353122570142739161 : Int) * 32 - (32 : Int) * 25989659636683470445000) * (25989659636683470445000 : Int) = (-17110306514113327705839 : Int) * 25989659636683470445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G021082X - pinnedEdge 6) = N3.frac (-17110306514113327705839) (25989659636683470445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G021082P06U = N3.frac (-17110306514113327705839) (25989659636683470445000) := by simp only [q11EdgeS005G021082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-17110306514113327705839 : Int) * 25989659636683470445000 = (-17110306514113327705839 : Int) * 25989659636683470445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G021082X - pinnedEdge 6) = q11EdgeS005G021082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G021082P06LogArgument_exact : q11EdgeS005G021082P06U ^ 2 + q11EdgeS005G021082Y ^ 2 = q11EdgeS005G021082P06LogArgument := by
  have hBridge1 : q11EdgeS005G021082P06U = N3.frac (-17110306514113327705839) (25989659636683470445000) := by simp only [q11EdgeS005G021082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-17110306514113327705839 : Int) * (-17110306514113327705839 : Int) * (675462408030653980970098047889188498025000000 : Int) = (292762589006908975762880278239402730914693921 : Int) * 25989659636683470445000 * 25989659636683470445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P06U * q11EdgeS005G021082P06U) = N3.frac (292762589006908975762880278239402730914693921) (675462408030653980970098047889188498025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P06U ^ 2) = (q11EdgeS005G021082P06U * q11EdgeS005G021082P06U) := pow_two q11EdgeS005G021082P06U
  have hBridge8 : (q11EdgeS005G021082P06U ^ 2) = N3.frac (292762589006908975762880278239402730914693921) (675462408030653980970098047889188498025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((292762589006908975762880278239402730914693921 : Int) * 27018496321226159238803921915567539921 + (22014374820146357472124900000000000000 : Int) * 675462408030653980970098047889188498025000000) * (675462408030653980970098047889188498025000000 : Int) = (843121959510567912566002778239402730914693921 : Int) * 675462408030653980970098047889188498025000000 * 27018496321226159238803921915567539921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G021082P06U ^ 2) + (q11EdgeS005G021082Y ^ 2)) = N3.frac (843121959510567912566002778239402730914693921) (675462408030653980970098047889188498025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G021082P06LogArgument = N3.frac (843121959510567912566002778239402730914693921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (843121959510567912566002778239402730914693921 : Int) * 675462408030653980970098047889188498025000000 = (843121959510567912566002778239402730914693921 : Int) * 675462408030653980970098047889188498025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G021082P06U ^ 2) + (q11EdgeS005G021082Y ^ 2)) = q11EdgeS005G021082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G021082P06AtanArgument_exact : q11EdgeS005G021082P06U / q11EdgeS005G021082Y = q11EdgeS005G021082P06AtanArgument := by
  have hBridge1 : q11EdgeS005G021082P06U = N3.frac (-17110306514113327705839) (25989659636683470445000) := by simp only [q11EdgeS005G021082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082Y = N3.frac (4691947870570000000) (5197931927336694089) := by simp only [q11EdgeS005G021082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4691947870570000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-17110306514113327705839 : Int) * 5197931927336694089 * (23459739352850000000000 : Int) = (-17110306514113327705839 : Int) * 25989659636683470445000 * (4691947870570000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P06U / q11EdgeS005G021082Y) = N3.frac (-17110306514113327705839) (23459739352850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G021082P06AtanArgument = N3.frac (-17110306514113327705839) (23459739352850000000000) := by simp only [q11EdgeS005G021082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-17110306514113327705839 : Int) * 23459739352850000000000 = (-17110306514113327705839 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G021082P06U / q11EdgeS005G021082Y) = q11EdgeS005G021082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G021082P06LogK : Int := 0
def q11EdgeS005G021082P06LogDown : Rat := ((686213168263 : Rat) / 549755813888)
def q11EdgeS005G021082P06LogUp : Rat := ((1372426336527 : Rat) / 1099511627776)
def q11EdgeS005G021082P06LogY : Rat := ((136457354375 : Rat) / 1235968982151)
theorem q11EdgeS005G021082P06LogK_exact : logRed q11EdgeS005G021082P06LogArgument = q11EdgeS005G021082P06LogK := by
  have hBridge1 : q11EdgeS005G021082P06LogArgument = N3.frac (843121959510567912566002778239402730914693921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (675462408030653980970098047889188498025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (174787467336088319588854803771852618755744481 : Int) * 843121959510567912566002778239402730914693921 + (-218172247938932405861933322271003670271899144 : Int) * 675462408030653980970098047889188498025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G021082P06LogArgument.num = (843121959510567912566002778239402730914693921 : Int) ∧ q11EdgeS005G021082P06LogArgument.den = (675462408030653980970098047889188498025000000 : Nat) := N3.canonical hInt2 (174787467336088319588854803771852618755744481) (-218172247938932405861933322271003670271899144) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 843121959510567912566002778239402730914693921 := by decide +kernel
  have hInt6 : (843121959510567912566002778239402730914693921 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 843121959510567912566002778239402730914693921 = 149 := N3.log2 hInt5 hInt6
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
  have hInt21 : (843121959510567912566002778239402730914693921 : Int) * 1 * (1350924816061307961940196095778376996050000000 : Int) = (843121959510567912566002778239402730914693921 : Int) * 675462408030653980970098047889188498025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082P06LogArgument / pow2z (1 : Int)) = N3.frac (843121959510567912566002778239402730914693921) (1350924816061307961940196095778376996050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (843121959510567912566002778239402730914693921 : Int) * 3 ≤ (4 : Int) * 1350924816061307961940196095778376996050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G021082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (1350924816061307961940196095778376996050000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (843121959510567912566002778239402730914693921 : Int) * 3 < (2 : Int) * 1350924816061307961940196095778376996050000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G021082P06LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 148 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G021082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G021082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 843121959510567912566002778239402730914693921 : Int) - (Nat.log2 675462408030653980970098047889188498025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G021082P06LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS005G021082P06LogDown_exact : rdn (q11EdgeS005G021082P06LogArgument / pow2z q11EdgeS005G021082P06LogK) = q11EdgeS005G021082P06LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G021082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G021082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G021082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P06LogArgument = N3.frac (843121959510567912566002778239402730914693921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (843121959510567912566002778239402730914693921 : Int) * 1 * (675462408030653980970098047889188498025000000 : Int) = (843121959510567912566002778239402730914693921 : Int) * 675462408030653980970098047889188498025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P06LogArgument / pow2z q11EdgeS005G021082P06LogK) = N3.frac (843121959510567912566002778239402730914693921) (675462408030653980970098047889188498025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (675462408030653980970098047889188498025000000 : Nat) := by decide +kernel
  have hInt17 : (1372426336526 : Int) * 675462408030653980970098047889188498025000000 ≤ (843121959510567912566002778239402730914693921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (843121959510567912566002778239402730914693921 : Int) * 1099511627776 < ((1372426336526 : Int)+1) * 675462408030653980970098047889188498025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G021082P06LogArgument / pow2z q11EdgeS005G021082P06LogK)) = N3.frac (1372426336526) 1099511627776 := root129_rdn_cert (1372426336526 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G021082P06LogDown = N3.frac (686213168263) (549755813888) := by simp only [q11EdgeS005G021082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1372426336526 : Int) * 549755813888 = (686213168263 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G021082P06LogArgument / pow2z q11EdgeS005G021082P06LogK)) = q11EdgeS005G021082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G021082P06LogUp_exact : rup (q11EdgeS005G021082P06LogArgument / pow2z q11EdgeS005G021082P06LogK) = q11EdgeS005G021082P06LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G021082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G021082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G021082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P06LogArgument = N3.frac (843121959510567912566002778239402730914693921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (843121959510567912566002778239402730914693921 : Int) * 1 * (675462408030653980970098047889188498025000000 : Int) = (843121959510567912566002778239402730914693921 : Int) * 675462408030653980970098047889188498025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P06LogArgument / pow2z q11EdgeS005G021082P06LogK) = N3.frac (843121959510567912566002778239402730914693921) (675462408030653980970098047889188498025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (675462408030653980970098047889188498025000000 : Nat) := by decide +kernel
  have hInt17 : ((1372426336527 : Int)-1) * 675462408030653980970098047889188498025000000 < (843121959510567912566002778239402730914693921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (843121959510567912566002778239402730914693921 : Int) * 1099511627776 ≤ (1372426336527 : Int) * 675462408030653980970098047889188498025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G021082P06LogArgument / pow2z q11EdgeS005G021082P06LogK)) = N3.frac (1372426336527) 1099511627776 := root129_rup_cert (1372426336527 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G021082P06LogUp = N3.frac (1372426336527) (1099511627776) := by simp only [q11EdgeS005G021082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1372426336527 : Int) * 1099511627776 = (1372426336527 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G021082P06LogArgument / pow2z q11EdgeS005G021082P06LogK)) = q11EdgeS005G021082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G021082P06LogY_exact : logCoordinate q11EdgeS005G021082P06LogDown = q11EdgeS005G021082P06LogY := by
  have hBridge1 : q11EdgeS005G021082P06LogDown = N3.frac (686213168263) (549755813888) := by simp only [q11EdgeS005G021082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((686213168263 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (136457354375 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G021082P06LogDown - (1 : Rat)) = N3.frac (136457354375) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((686213168263 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1235968982151 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G021082P06LogDown + (1 : Rat)) = N3.frac (1235968982151) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1235968982151 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1235968982151 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (136457354375 : Int) * 549755813888 * (1235968982151 : Int) = (136457354375 : Int) * 549755813888 * (1235968982151 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G021082P06LogDown - (1 : Rat)) / (q11EdgeS005G021082P06LogDown + (1 : Rat))) = N3.frac (136457354375) (1235968982151) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G021082P06LogDown = ((q11EdgeS005G021082P06LogDown - (1 : Rat)) / (q11EdgeS005G021082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G021082P06LogDown = N3.frac (136457354375) (1235968982151) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G021082P06LogY = N3.frac (136457354375) (1235968982151) := by simp only [q11EdgeS005G021082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1235968982151 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1235968982151 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (136457354375 : Int) * 1235968982151 = (136457354375 : Int) * 1235968982151 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G021082P06LogDown = q11EdgeS005G021082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G021082P06LogH0 : Rat := ((214397225839021492902010999255639143861728114943178721657055899286877918309739567323719994195572689216567937776798538442484 : Rat) / 213523258729631492193589815819988842029612788786444409976283944629259080066252126686373825165504974426116143579089430239359)
def q11EdgeS005G021082P06LogH1 : Rat := ((46935472570429228937591639177091557268364195399897727638523874673446078456040918821925952627346053 : Rat) / 139775175174667502110453846081170829123328437055679368674297964096700600333850826636744520434538159)
def q11EdgeS005G021082P06LogH2 : Rat := ((92302969739863144342048008159591486054289220281286721210030246678252887584 : Rat) / 457493476620440494965443268971953653777895950741396688675971292027074984795)
def q11EdgeS005G021082P06LogH3 : Rat := ((8638540140727984820893161368930456659081879579037 : Rat) / 59896267241649813466452617442575398785172083615759)
def q11EdgeS005G021082P06LogH4 : Rat := ((628570298492606944711868 : Rat) / 5601270857744389507484937)
def q11EdgeS005G021082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G021082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G021082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G021082P06LogP1 : Rat := ((18620609563024331640625 : Rat) / 1527619324839378956586801)
def q11EdgeS005G021082P06LogP2 : Rat := ((346727100498593190929211300622485504150390625 : Rat) / 2333620801622720005186465614645794757863847413601)
def q11EdgeS005G021082P06LogP3 : Rat := ((6456269963303802878267436828258483010593075018141806125640869140625 : Rat) / 3564884233406029830899557940041197302165422992790104067604971106704480401)
def q11EdgeS005G021082P06LogP4 : Rat := ((120219682220161542589858649145098141278467518237609132402655439205490984022617340087890625 : Rat) / 5445786045766266315991708288876785550259549495675819558738881718053270142877304933899137159787201)
def q11EdgeS005G021082P06LogP5 : Rat := ((2238563764412486233457386421873218296483903807534044666777512176632569994144278193280115374363958835601806640625 : Rat) / 8319088002453175020529473343635928910244654108562769219855218621919184937646186754014564616837856146472057542042445334001)
def q11EdgeS005G021082P06LogP6 : Rat := ((41683421839058888164354291939414045962763522301042764618808479171838106273343185743291755609023772993992906776838935911655426025390625 : Rat) / 12708399597586896973767840837825970881612665924226762317890237612878146296076596272238664461689658914401289772492951487851025545192879647393120801)
theorem q11EdgeS005G021082P06LogH6_exact : hsum (q11EdgeS005G021082P06LogY ^ 2) 6 0 = q11EdgeS005G021082P06LogH6 := by
  have hBridge1 : q11EdgeS005G021082P06LogY = N3.frac (136457354375) (1235968982151) := by simp only [q11EdgeS005G021082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1235968982151 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1235968982151 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1527619324839378956586801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (136457354375 : Int) * (136457354375 : Int) * (1527619324839378956586801 : Int) = (18620609563024331640625 : Int) * 1235968982151 * 1235968982151 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogY) = N3.frac (18620609563024331640625) (1527619324839378956586801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P06LogY ^ 2) = (q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogY) := pow_two q11EdgeS005G021082P06LogY
  have hBridge8 : (q11EdgeS005G021082P06LogY ^ 2) = N3.frac (18620609563024331640625) (1527619324839378956586801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G021082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G021082P06LogH5_exact : hsum (q11EdgeS005G021082P06LogY ^ 2) 5 1 = q11EdgeS005G021082P06LogH5 := by
  have hBridge1 : q11EdgeS005G021082P06LogY = N3.frac (136457354375) (1235968982151) := by simp only [q11EdgeS005G021082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1235968982151 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1235968982151 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1527619324839378956586801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (136457354375 : Int) * (136457354375 : Int) * (1527619324839378956586801 : Int) = (18620609563024331640625 : Int) * 1235968982151 * 1235968982151 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogY) = N3.frac (18620609563024331640625) (1527619324839378956586801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P06LogY ^ 2) = (q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogY) := pow_two q11EdgeS005G021082P06LogY
  have hBridge8 : (q11EdgeS005G021082P06LogY ^ 2) = N3.frac (18620609563024331640625) (1527619324839378956586801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1527619324839378956586801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18620609563024331640625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1527619324839378956586801 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P06LogY ^ 2) * q11EdgeS005G021082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G021082P06LogY ^ 2) * q11EdgeS005G021082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G021082P06LogY ^ 2) * q11EdgeS005G021082P06LogH6)) = q11EdgeS005G021082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P06LogY ^ 2) 5 0 q11EdgeS005G021082P06LogH6 q11EdgeS005G021082P06LogH5 q11EdgeS005G021082P06LogH6_exact hBridge32
theorem q11EdgeS005G021082P06LogH4_exact : hsum (q11EdgeS005G021082P06LogY ^ 2) 4 2 = q11EdgeS005G021082P06LogH4 := by
  have hBridge1 : q11EdgeS005G021082P06LogY = N3.frac (136457354375) (1235968982151) := by simp only [q11EdgeS005G021082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1235968982151 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1235968982151 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1527619324839378956586801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (136457354375 : Int) * (136457354375 : Int) * (1527619324839378956586801 : Int) = (18620609563024331640625 : Int) * 1235968982151 * 1235968982151 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogY) = N3.frac (18620609563024331640625) (1527619324839378956586801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P06LogY ^ 2) = (q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogY) := pow_two q11EdgeS005G021082P06LogY
  have hBridge8 : (q11EdgeS005G021082P06LogY ^ 2) = N3.frac (18620609563024331640625) (1527619324839378956586801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P06LogH4 = N3.frac (628570298492606944711868) (5601270857744389507484937) := by simp only [q11EdgeS005G021082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1527619324839378956586801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16803812573233168522454811 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18620609563024331640625 : Int) * (1 : Int) * (16803812573233168522454811 : Int) = (18620609563024331640625 : Int) * 1527619324839378956586801 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P06LogY ^ 2) * q11EdgeS005G021082P06LogH5) = N3.frac (18620609563024331640625) (16803812573233168522454811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16803812573233168522454811 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5601270857744389507484937 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16803812573233168522454811 + (18620609563024331640625 : Int) * 9) * (5601270857744389507484937 : Int) = (628570298492606944711868 : Int) * 9 * 16803812573233168522454811 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G021082P06LogY ^ 2) * q11EdgeS005G021082P06LogH5)) = N3.frac (628570298492606944711868) (5601270857744389507484937) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5601270857744389507484937 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5601270857744389507484937 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (628570298492606944711868 : Int) * 5601270857744389507484937 = (628570298492606944711868 : Int) * 5601270857744389507484937 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G021082P06LogY ^ 2) * q11EdgeS005G021082P06LogH5)) = q11EdgeS005G021082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P06LogY ^ 2) 4 1 q11EdgeS005G021082P06LogH5 q11EdgeS005G021082P06LogH4 q11EdgeS005G021082P06LogH5_exact hBridge32
theorem q11EdgeS005G021082P06LogH3_exact : hsum (q11EdgeS005G021082P06LogY ^ 2) 3 3 = q11EdgeS005G021082P06LogH3 := by
  have hBridge1 : q11EdgeS005G021082P06LogY = N3.frac (136457354375) (1235968982151) := by simp only [q11EdgeS005G021082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1235968982151 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1235968982151 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1527619324839378956586801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (136457354375 : Int) * (136457354375 : Int) * (1527619324839378956586801 : Int) = (18620609563024331640625 : Int) * 1235968982151 * 1235968982151 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogY) = N3.frac (18620609563024331640625) (1527619324839378956586801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P06LogY ^ 2) = (q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogY) := pow_two q11EdgeS005G021082P06LogY
  have hBridge8 : (q11EdgeS005G021082P06LogY ^ 2) = N3.frac (18620609563024331640625) (1527619324839378956586801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P06LogH3 = N3.frac (8638540140727984820893161368930456659081879579037) (59896267241649813466452617442575398785172083615759) := by simp only [q11EdgeS005G021082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P06LogH4 = N3.frac (628570298492606944711868) (5601270857744389507484937) := by simp only [q11EdgeS005G021082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1527619324839378956586801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5601270857744389507484937 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8556609605949973352350373920367914112167440516537 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18620609563024331640625 : Int) * (628570298492606944711868 : Int) * (8556609605949973352350373920367914112167440516537 : Int) = (11704362111144495506112492651791792416348437500 : Int) * 1527619324839378956586801 * 5601270857744389507484937 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P06LogY ^ 2) * q11EdgeS005G021082P06LogH4) = N3.frac (11704362111144495506112492651791792416348437500) (8556609605949973352350373920367914112167440516537) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8556609605949973352350373920367914112167440516537 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (59896267241649813466452617442575398785172083615759 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8556609605949973352350373920367914112167440516537 + (11704362111144495506112492651791792416348437500 : Int) * 7) * (59896267241649813466452617442575398785172083615759 : Int) = (8638540140727984820893161368930456659081879579037 : Int) * 7 * 8556609605949973352350373920367914112167440516537 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G021082P06LogY ^ 2) * q11EdgeS005G021082P06LogH4)) = N3.frac (8638540140727984820893161368930456659081879579037) (59896267241649813466452617442575398785172083615759) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59896267241649813466452617442575398785172083615759 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (59896267241649813466452617442575398785172083615759 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8638540140727984820893161368930456659081879579037 : Int) * 59896267241649813466452617442575398785172083615759 = (8638540140727984820893161368930456659081879579037 : Int) * 59896267241649813466452617442575398785172083615759 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G021082P06LogY ^ 2) * q11EdgeS005G021082P06LogH4)) = q11EdgeS005G021082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P06LogY ^ 2) 3 2 q11EdgeS005G021082P06LogH4 q11EdgeS005G021082P06LogH3 q11EdgeS005G021082P06LogH4_exact hBridge32
theorem q11EdgeS005G021082P06LogH2_exact : hsum (q11EdgeS005G021082P06LogY ^ 2) 2 4 = q11EdgeS005G021082P06LogH2 := by
  have hBridge1 : q11EdgeS005G021082P06LogY = N3.frac (136457354375) (1235968982151) := by simp only [q11EdgeS005G021082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1235968982151 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1235968982151 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1527619324839378956586801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (136457354375 : Int) * (136457354375 : Int) * (1527619324839378956586801 : Int) = (18620609563024331640625 : Int) * 1235968982151 * 1235968982151 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogY) = N3.frac (18620609563024331640625) (1527619324839378956586801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P06LogY ^ 2) = (q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogY) := pow_two q11EdgeS005G021082P06LogY
  have hBridge8 : (q11EdgeS005G021082P06LogY ^ 2) = N3.frac (18620609563024331640625) (1527619324839378956586801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P06LogH2 = N3.frac (92302969739863144342048008159591486054289220281286721210030246678252887584) (457493476620440494965443268971953653777895950741396688675971292027074984795) := by simp only [q11EdgeS005G021082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P06LogH3 = N3.frac (8638540140727984820893161368930456659081879579037) (59896267241649813466452617442575398785172083615759) := by simp only [q11EdgeS005G021082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1527619324839378956586801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (59896267241649813466452617442575398785172083615759 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (91498695324088098993088653794390730755579190148279337735194258405414996959 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18620609563024331640625 : Int) * (8638540140727984820893161368930456659081879579037 : Int) * (91498695324088098993088653794390730755579190148279337735194258405414996959 : Int) = (160854883155009069791870873040151059742006026601476694967197654567578125 : Int) * 1527619324839378956586801 * 59896267241649813466452617442575398785172083615759 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P06LogY ^ 2) * q11EdgeS005G021082P06LogH3) = N3.frac (160854883155009069791870873040151059742006026601476694967197654567578125) (91498695324088098993088653794390730755579190148279337735194258405414996959) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (91498695324088098993088653794390730755579190148279337735194258405414996959 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (457493476620440494965443268971953653777895950741396688675971292027074984795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 91498695324088098993088653794390730755579190148279337735194258405414996959 + (160854883155009069791870873040151059742006026601476694967197654567578125 : Int) * 5) * (457493476620440494965443268971953653777895950741396688675971292027074984795 : Int) = (92302969739863144342048008159591486054289220281286721210030246678252887584 : Int) * 5 * 91498695324088098993088653794390730755579190148279337735194258405414996959 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G021082P06LogY ^ 2) * q11EdgeS005G021082P06LogH3)) = N3.frac (92302969739863144342048008159591486054289220281286721210030246678252887584) (457493476620440494965443268971953653777895950741396688675971292027074984795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (457493476620440494965443268971953653777895950741396688675971292027074984795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (457493476620440494965443268971953653777895950741396688675971292027074984795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (92302969739863144342048008159591486054289220281286721210030246678252887584 : Int) * 457493476620440494965443268971953653777895950741396688675971292027074984795 = (92302969739863144342048008159591486054289220281286721210030246678252887584 : Int) * 457493476620440494965443268971953653777895950741396688675971292027074984795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G021082P06LogY ^ 2) * q11EdgeS005G021082P06LogH3)) = q11EdgeS005G021082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P06LogY ^ 2) 2 3 q11EdgeS005G021082P06LogH3 q11EdgeS005G021082P06LogH2 q11EdgeS005G021082P06LogH3_exact hBridge32
theorem q11EdgeS005G021082P06LogH1_exact : hsum (q11EdgeS005G021082P06LogY ^ 2) 1 5 = q11EdgeS005G021082P06LogH1 := by
  have hBridge1 : q11EdgeS005G021082P06LogY = N3.frac (136457354375) (1235968982151) := by simp only [q11EdgeS005G021082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1235968982151 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1235968982151 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1527619324839378956586801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (136457354375 : Int) * (136457354375 : Int) * (1527619324839378956586801 : Int) = (18620609563024331640625 : Int) * 1235968982151 * 1235968982151 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogY) = N3.frac (18620609563024331640625) (1527619324839378956586801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P06LogY ^ 2) = (q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogY) := pow_two q11EdgeS005G021082P06LogY
  have hBridge8 : (q11EdgeS005G021082P06LogY ^ 2) = N3.frac (18620609563024331640625) (1527619324839378956586801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P06LogH1 = N3.frac (46935472570429228937591639177091557268364195399897727638523874673446078456040918821925952627346053) (139775175174667502110453846081170829123328437055679368674297964096700600333850826636744520434538159) := by simp only [q11EdgeS005G021082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P06LogH2 = N3.frac (92302969739863144342048008159591486054289220281286721210030246678252887584) (457493476620440494965443268971953653777895950741396688675971292027074984795) := by simp only [q11EdgeS005G021082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1527619324839378956586801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (457493476620440494965443268971953653777895950741396688675971292027074984795 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (139775175174667502110453846081170829123328437055679368674297964096700600333850826636744520434538159 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18620609563024331640625 : Int) * (92302969739863144342048008159591486054289220281286721210030246678252887584 : Int) * (139775175174667502110453846081170829123328437055679368674297964096700600333850826636744520434538159 : Int) = (343747512206728234107023816701280893921383048004604747091219974545878344757309943011112482500000 : Int) * 1527619324839378956586801 * 457493476620440494965443268971953653777895950741396688675971292027074984795 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P06LogY ^ 2) * q11EdgeS005G021082P06LogH2) = N3.frac (343747512206728234107023816701280893921383048004604747091219974545878344757309943011112482500000) (139775175174667502110453846081170829123328437055679368674297964096700600333850826636744520434538159) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (139775175174667502110453846081170829123328437055679368674297964096700600333850826636744520434538159 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (139775175174667502110453846081170829123328437055679368674297964096700600333850826636744520434538159 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 139775175174667502110453846081170829123328437055679368674297964096700600333850826636744520434538159 + (343747512206728234107023816701280893921383048004604747091219974545878344757309943011112482500000 : Int) * 3) * (139775175174667502110453846081170829123328437055679368674297964096700600333850826636744520434538159 : Int) = (46935472570429228937591639177091557268364195399897727638523874673446078456040918821925952627346053 : Int) * 3 * 139775175174667502110453846081170829123328437055679368674297964096700600333850826636744520434538159 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G021082P06LogY ^ 2) * q11EdgeS005G021082P06LogH2)) = N3.frac (46935472570429228937591639177091557268364195399897727638523874673446078456040918821925952627346053) (139775175174667502110453846081170829123328437055679368674297964096700600333850826636744520434538159) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (139775175174667502110453846081170829123328437055679368674297964096700600333850826636744520434538159 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (139775175174667502110453846081170829123328437055679368674297964096700600333850826636744520434538159 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (46935472570429228937591639177091557268364195399897727638523874673446078456040918821925952627346053 : Int) * 139775175174667502110453846081170829123328437055679368674297964096700600333850826636744520434538159 = (46935472570429228937591639177091557268364195399897727638523874673446078456040918821925952627346053 : Int) * 139775175174667502110453846081170829123328437055679368674297964096700600333850826636744520434538159 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G021082P06LogY ^ 2) * q11EdgeS005G021082P06LogH2)) = q11EdgeS005G021082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P06LogY ^ 2) 1 4 q11EdgeS005G021082P06LogH2 q11EdgeS005G021082P06LogH1 q11EdgeS005G021082P06LogH2_exact hBridge32
theorem q11EdgeS005G021082P06LogH0_exact : hsum (q11EdgeS005G021082P06LogY ^ 2) 0 6 = q11EdgeS005G021082P06LogH0 := by
  have hBridge1 : q11EdgeS005G021082P06LogY = N3.frac (136457354375) (1235968982151) := by simp only [q11EdgeS005G021082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1235968982151 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1235968982151 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1527619324839378956586801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (136457354375 : Int) * (136457354375 : Int) * (1527619324839378956586801 : Int) = (18620609563024331640625 : Int) * 1235968982151 * 1235968982151 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogY) = N3.frac (18620609563024331640625) (1527619324839378956586801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P06LogY ^ 2) = (q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogY) := pow_two q11EdgeS005G021082P06LogY
  have hBridge8 : (q11EdgeS005G021082P06LogY ^ 2) = N3.frac (18620609563024331640625) (1527619324839378956586801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P06LogH0 = N3.frac (214397225839021492902010999255639143861728114943178721657055899286877918309739567323719994195572689216567937776798538442484) (213523258729631492193589815819988842029612788786444409976283944629259080066252126686373825165504974426116143579089430239359) := by simp only [q11EdgeS005G021082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P06LogH1 = N3.frac (46935472570429228937591639177091557268364195399897727638523874673446078456040918821925952627346053) (139775175174667502110453846081170829123328437055679368674297964096700600333850826636744520434538159) := by simp only [q11EdgeS005G021082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1527619324839378956586801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (139775175174667502110453846081170829123328437055679368674297964096700600333850826636744520434538159 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (213523258729631492193589815819988842029612788786444409976283944629259080066252126686373825165504974426116143579089430239359 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18620609563024331640625 : Int) * (46935472570429228937591639177091557268364195399897727638523874673446078456040918821925952627346053 : Int) * (213523258729631492193589815819988842029612788786444409976283944629259080066252126686373825165504974426116143579089430239359 : Int) = (873967109390000708421183435650301832115326156734311680771954657618838243487440637346169030067714790451794197709108203125 : Int) * 1527619324839378956586801 * 139775175174667502110453846081170829123328437055679368674297964096700600333850826636744520434538159 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P06LogY ^ 2) * q11EdgeS005G021082P06LogH1) = N3.frac (873967109390000708421183435650301832115326156734311680771954657618838243487440637346169030067714790451794197709108203125) (213523258729631492193589815819988842029612788786444409976283944629259080066252126686373825165504974426116143579089430239359) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (213523258729631492193589815819988842029612788786444409976283944629259080066252126686373825165504974426116143579089430239359 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (213523258729631492193589815819988842029612788786444409976283944629259080066252126686373825165504974426116143579089430239359 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 213523258729631492193589815819988842029612788786444409976283944629259080066252126686373825165504974426116143579089430239359 + (873967109390000708421183435650301832115326156734311680771954657618838243487440637346169030067714790451794197709108203125 : Int) * 1) * (213523258729631492193589815819988842029612788786444409976283944629259080066252126686373825165504974426116143579089430239359 : Int) = (214397225839021492902010999255639143861728114943178721657055899286877918309739567323719994195572689216567937776798538442484 : Int) * 1 * 213523258729631492193589815819988842029612788786444409976283944629259080066252126686373825165504974426116143579089430239359 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G021082P06LogY ^ 2) * q11EdgeS005G021082P06LogH1)) = N3.frac (214397225839021492902010999255639143861728114943178721657055899286877918309739567323719994195572689216567937776798538442484) (213523258729631492193589815819988842029612788786444409976283944629259080066252126686373825165504974426116143579089430239359) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (213523258729631492193589815819988842029612788786444409976283944629259080066252126686373825165504974426116143579089430239359 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (213523258729631492193589815819988842029612788786444409976283944629259080066252126686373825165504974426116143579089430239359 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (214397225839021492902010999255639143861728114943178721657055899286877918309739567323719994195572689216567937776798538442484 : Int) * 213523258729631492193589815819988842029612788786444409976283944629259080066252126686373825165504974426116143579089430239359 = (214397225839021492902010999255639143861728114943178721657055899286877918309739567323719994195572689216567937776798538442484 : Int) * 213523258729631492193589815819988842029612788786444409976283944629259080066252126686373825165504974426116143579089430239359 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G021082P06LogY ^ 2) * q11EdgeS005G021082P06LogH1)) = q11EdgeS005G021082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P06LogY ^ 2) 0 5 q11EdgeS005G021082P06LogH1 q11EdgeS005G021082P06LogH0 q11EdgeS005G021082P06LogH1_exact hBridge32
theorem q11EdgeS005G021082P06LogP0_exact : (q11EdgeS005G021082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G021082P06LogP0 := by
  have hBridge1 : q11EdgeS005G021082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G021082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G021082P06LogP1_exact : (q11EdgeS005G021082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G021082P06LogP1 := by
  have hBridge1 : q11EdgeS005G021082P06LogP1 = N3.frac (18620609563024331640625) (1527619324839378956586801) := by simp only [q11EdgeS005G021082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P06LogY = N3.frac (136457354375) (1235968982151) := by simp only [q11EdgeS005G021082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1235968982151 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1235968982151 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1527619324839378956586801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (136457354375 : Int) * (136457354375 : Int) * (1527619324839378956586801 : Int) = (18620609563024331640625 : Int) * 1235968982151 * 1235968982151 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogY) = N3.frac (18620609563024331640625) (1527619324839378956586801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P06LogY ^ 2) = (q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogY) := pow_two q11EdgeS005G021082P06LogY
  have hBridge10 : (q11EdgeS005G021082P06LogY ^ 2) = N3.frac (18620609563024331640625) (1527619324839378956586801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1527619324839378956586801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1527619324839378956586801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (18620609563024331640625 : Int) * (1527619324839378956586801 : Int) = (18620609563024331640625 : Int) * 1 * 1527619324839378956586801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P06LogP0 * (q11EdgeS005G021082P06LogY ^ 2)) = N3.frac (18620609563024331640625) (1527619324839378956586801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1527619324839378956586801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1527619324839378956586801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18620609563024331640625 : Int) * 1527619324839378956586801 = (18620609563024331640625 : Int) * 1527619324839378956586801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P06LogP0 * (q11EdgeS005G021082P06LogY ^ 2)) = q11EdgeS005G021082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P06LogY ^ 2) 0 q11EdgeS005G021082P06LogP0 q11EdgeS005G021082P06LogP1 q11EdgeS005G021082P06LogP0_exact hBridge19
theorem q11EdgeS005G021082P06LogP2_exact : (q11EdgeS005G021082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G021082P06LogP2 := by
  have hBridge1 : q11EdgeS005G021082P06LogP2 = N3.frac (346727100498593190929211300622485504150390625) (2333620801622720005186465614645794757863847413601) := by simp only [q11EdgeS005G021082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P06LogP1 = N3.frac (18620609563024331640625) (1527619324839378956586801) := by simp only [q11EdgeS005G021082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P06LogY = N3.frac (136457354375) (1235968982151) := by simp only [q11EdgeS005G021082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1235968982151 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1235968982151 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1527619324839378956586801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (136457354375 : Int) * (136457354375 : Int) * (1527619324839378956586801 : Int) = (18620609563024331640625 : Int) * 1235968982151 * 1235968982151 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogY) = N3.frac (18620609563024331640625) (1527619324839378956586801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P06LogY ^ 2) = (q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogY) := pow_two q11EdgeS005G021082P06LogY
  have hBridge10 : (q11EdgeS005G021082P06LogY ^ 2) = N3.frac (18620609563024331640625) (1527619324839378956586801) := hBridge9.trans hBridge8
  have hInt11 : (1527619324839378956586801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1527619324839378956586801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2333620801622720005186465614645794757863847413601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (18620609563024331640625 : Int) * (18620609563024331640625 : Int) * (2333620801622720005186465614645794757863847413601 : Int) = (346727100498593190929211300622485504150390625 : Int) * 1527619324839378956586801 * 1527619324839378956586801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P06LogP1 * (q11EdgeS005G021082P06LogY ^ 2)) = N3.frac (346727100498593190929211300622485504150390625) (2333620801622720005186465614645794757863847413601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2333620801622720005186465614645794757863847413601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2333620801622720005186465614645794757863847413601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (346727100498593190929211300622485504150390625 : Int) * 2333620801622720005186465614645794757863847413601 = (346727100498593190929211300622485504150390625 : Int) * 2333620801622720005186465614645794757863847413601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P06LogP1 * (q11EdgeS005G021082P06LogY ^ 2)) = q11EdgeS005G021082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P06LogY ^ 2) 1 q11EdgeS005G021082P06LogP1 q11EdgeS005G021082P06LogP2 q11EdgeS005G021082P06LogP1_exact hBridge19
theorem q11EdgeS005G021082P06LogP3_exact : (q11EdgeS005G021082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G021082P06LogP3 := by
  have hBridge1 : q11EdgeS005G021082P06LogP3 = N3.frac (6456269963303802878267436828258483010593075018141806125640869140625) (3564884233406029830899557940041197302165422992790104067604971106704480401) := by simp only [q11EdgeS005G021082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P06LogP2 = N3.frac (346727100498593190929211300622485504150390625) (2333620801622720005186465614645794757863847413601) := by simp only [q11EdgeS005G021082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P06LogY = N3.frac (136457354375) (1235968982151) := by simp only [q11EdgeS005G021082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1235968982151 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1235968982151 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1527619324839378956586801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (136457354375 : Int) * (136457354375 : Int) * (1527619324839378956586801 : Int) = (18620609563024331640625 : Int) * 1235968982151 * 1235968982151 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogY) = N3.frac (18620609563024331640625) (1527619324839378956586801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P06LogY ^ 2) = (q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogY) := pow_two q11EdgeS005G021082P06LogY
  have hBridge10 : (q11EdgeS005G021082P06LogY ^ 2) = N3.frac (18620609563024331640625) (1527619324839378956586801) := hBridge9.trans hBridge8
  have hInt11 : (2333620801622720005186465614645794757863847413601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1527619324839378956586801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3564884233406029830899557940041197302165422992790104067604971106704480401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (346727100498593190929211300622485504150390625 : Int) * (18620609563024331640625 : Int) * (3564884233406029830899557940041197302165422992790104067604971106704480401 : Int) = (6456269963303802878267436828258483010593075018141806125640869140625 : Int) * 2333620801622720005186465614645794757863847413601 * 1527619324839378956586801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P06LogP2 * (q11EdgeS005G021082P06LogY ^ 2)) = N3.frac (6456269963303802878267436828258483010593075018141806125640869140625) (3564884233406029830899557940041197302165422992790104067604971106704480401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3564884233406029830899557940041197302165422992790104067604971106704480401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3564884233406029830899557940041197302165422992790104067604971106704480401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6456269963303802878267436828258483010593075018141806125640869140625 : Int) * 3564884233406029830899557940041197302165422992790104067604971106704480401 = (6456269963303802878267436828258483010593075018141806125640869140625 : Int) * 3564884233406029830899557940041197302165422992790104067604971106704480401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P06LogP2 * (q11EdgeS005G021082P06LogY ^ 2)) = q11EdgeS005G021082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P06LogY ^ 2) 2 q11EdgeS005G021082P06LogP2 q11EdgeS005G021082P06LogP3 q11EdgeS005G021082P06LogP2_exact hBridge19
theorem q11EdgeS005G021082P06LogP4_exact : (q11EdgeS005G021082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G021082P06LogP4 := by
  have hBridge1 : q11EdgeS005G021082P06LogP4 = N3.frac (120219682220161542589858649145098141278467518237609132402655439205490984022617340087890625) (5445786045766266315991708288876785550259549495675819558738881718053270142877304933899137159787201) := by simp only [q11EdgeS005G021082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P06LogP3 = N3.frac (6456269963303802878267436828258483010593075018141806125640869140625) (3564884233406029830899557940041197302165422992790104067604971106704480401) := by simp only [q11EdgeS005G021082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P06LogY = N3.frac (136457354375) (1235968982151) := by simp only [q11EdgeS005G021082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1235968982151 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1235968982151 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1527619324839378956586801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (136457354375 : Int) * (136457354375 : Int) * (1527619324839378956586801 : Int) = (18620609563024331640625 : Int) * 1235968982151 * 1235968982151 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogY) = N3.frac (18620609563024331640625) (1527619324839378956586801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P06LogY ^ 2) = (q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogY) := pow_two q11EdgeS005G021082P06LogY
  have hBridge10 : (q11EdgeS005G021082P06LogY ^ 2) = N3.frac (18620609563024331640625) (1527619324839378956586801) := hBridge9.trans hBridge8
  have hInt11 : (3564884233406029830899557940041197302165422992790104067604971106704480401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1527619324839378956586801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5445786045766266315991708288876785550259549495675819558738881718053270142877304933899137159787201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6456269963303802878267436828258483010593075018141806125640869140625 : Int) * (18620609563024331640625 : Int) * (5445786045766266315991708288876785550259549495675819558738881718053270142877304933899137159787201 : Int) = (120219682220161542589858649145098141278467518237609132402655439205490984022617340087890625 : Int) * 3564884233406029830899557940041197302165422992790104067604971106704480401 * 1527619324839378956586801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P06LogP3 * (q11EdgeS005G021082P06LogY ^ 2)) = N3.frac (120219682220161542589858649145098141278467518237609132402655439205490984022617340087890625) (5445786045766266315991708288876785550259549495675819558738881718053270142877304933899137159787201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5445786045766266315991708288876785550259549495675819558738881718053270142877304933899137159787201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5445786045766266315991708288876785550259549495675819558738881718053270142877304933899137159787201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (120219682220161542589858649145098141278467518237609132402655439205490984022617340087890625 : Int) * 5445786045766266315991708288876785550259549495675819558738881718053270142877304933899137159787201 = (120219682220161542589858649145098141278467518237609132402655439205490984022617340087890625 : Int) * 5445786045766266315991708288876785550259549495675819558738881718053270142877304933899137159787201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P06LogP3 * (q11EdgeS005G021082P06LogY ^ 2)) = q11EdgeS005G021082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P06LogY ^ 2) 3 q11EdgeS005G021082P06LogP3 q11EdgeS005G021082P06LogP4 q11EdgeS005G021082P06LogP3_exact hBridge19
theorem q11EdgeS005G021082P06LogP5_exact : (q11EdgeS005G021082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G021082P06LogP5 := by
  have hBridge1 : q11EdgeS005G021082P06LogP5 = N3.frac (2238563764412486233457386421873218296483903807534044666777512176632569994144278193280115374363958835601806640625) (8319088002453175020529473343635928910244654108562769219855218621919184937646186754014564616837856146472057542042445334001) := by simp only [q11EdgeS005G021082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P06LogP4 = N3.frac (120219682220161542589858649145098141278467518237609132402655439205490984022617340087890625) (5445786045766266315991708288876785550259549495675819558738881718053270142877304933899137159787201) := by simp only [q11EdgeS005G021082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P06LogY = N3.frac (136457354375) (1235968982151) := by simp only [q11EdgeS005G021082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1235968982151 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1235968982151 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1527619324839378956586801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (136457354375 : Int) * (136457354375 : Int) * (1527619324839378956586801 : Int) = (18620609563024331640625 : Int) * 1235968982151 * 1235968982151 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogY) = N3.frac (18620609563024331640625) (1527619324839378956586801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P06LogY ^ 2) = (q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogY) := pow_two q11EdgeS005G021082P06LogY
  have hBridge10 : (q11EdgeS005G021082P06LogY ^ 2) = N3.frac (18620609563024331640625) (1527619324839378956586801) := hBridge9.trans hBridge8
  have hInt11 : (5445786045766266315991708288876785550259549495675819558738881718053270142877304933899137159787201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1527619324839378956586801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8319088002453175020529473343635928910244654108562769219855218621919184937646186754014564616837856146472057542042445334001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (120219682220161542589858649145098141278467518237609132402655439205490984022617340087890625 : Int) * (18620609563024331640625 : Int) * (8319088002453175020529473343635928910244654108562769219855218621919184937646186754014564616837856146472057542042445334001 : Int) = (2238563764412486233457386421873218296483903807534044666777512176632569994144278193280115374363958835601806640625 : Int) * 5445786045766266315991708288876785550259549495675819558738881718053270142877304933899137159787201 * 1527619324839378956586801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P06LogP4 * (q11EdgeS005G021082P06LogY ^ 2)) = N3.frac (2238563764412486233457386421873218296483903807534044666777512176632569994144278193280115374363958835601806640625) (8319088002453175020529473343635928910244654108562769219855218621919184937646186754014564616837856146472057542042445334001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8319088002453175020529473343635928910244654108562769219855218621919184937646186754014564616837856146472057542042445334001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8319088002453175020529473343635928910244654108562769219855218621919184937646186754014564616837856146472057542042445334001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2238563764412486233457386421873218296483903807534044666777512176632569994144278193280115374363958835601806640625 : Int) * 8319088002453175020529473343635928910244654108562769219855218621919184937646186754014564616837856146472057542042445334001 = (2238563764412486233457386421873218296483903807534044666777512176632569994144278193280115374363958835601806640625 : Int) * 8319088002453175020529473343635928910244654108562769219855218621919184937646186754014564616837856146472057542042445334001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P06LogP4 * (q11EdgeS005G021082P06LogY ^ 2)) = q11EdgeS005G021082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P06LogY ^ 2) 4 q11EdgeS005G021082P06LogP4 q11EdgeS005G021082P06LogP5 q11EdgeS005G021082P06LogP4_exact hBridge19
theorem q11EdgeS005G021082P06LogP6_exact : (q11EdgeS005G021082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G021082P06LogP6 := by
  have hBridge1 : q11EdgeS005G021082P06LogP6 = N3.frac (41683421839058888164354291939414045962763522301042764618808479171838106273343185743291755609023772993992906776838935911655426025390625) (12708399597586896973767840837825970881612665924226762317890237612878146296076596272238664461689658914401289772492951487851025545192879647393120801) := by simp only [q11EdgeS005G021082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P06LogP5 = N3.frac (2238563764412486233457386421873218296483903807534044666777512176632569994144278193280115374363958835601806640625) (8319088002453175020529473343635928910244654108562769219855218621919184937646186754014564616837856146472057542042445334001) := by simp only [q11EdgeS005G021082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P06LogY = N3.frac (136457354375) (1235968982151) := by simp only [q11EdgeS005G021082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1235968982151 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1235968982151 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1527619324839378956586801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (136457354375 : Int) * (136457354375 : Int) * (1527619324839378956586801 : Int) = (18620609563024331640625 : Int) * 1235968982151 * 1235968982151 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogY) = N3.frac (18620609563024331640625) (1527619324839378956586801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P06LogY ^ 2) = (q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogY) := pow_two q11EdgeS005G021082P06LogY
  have hBridge10 : (q11EdgeS005G021082P06LogY ^ 2) = N3.frac (18620609563024331640625) (1527619324839378956586801) := hBridge9.trans hBridge8
  have hInt11 : (8319088002453175020529473343635928910244654108562769219855218621919184937646186754014564616837856146472057542042445334001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1527619324839378956586801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12708399597586896973767840837825970881612665924226762317890237612878146296076596272238664461689658914401289772492951487851025545192879647393120801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2238563764412486233457386421873218296483903807534044666777512176632569994144278193280115374363958835601806640625 : Int) * (18620609563024331640625 : Int) * (12708399597586896973767840837825970881612665924226762317890237612878146296076596272238664461689658914401289772492951487851025545192879647393120801 : Int) = (41683421839058888164354291939414045962763522301042764618808479171838106273343185743291755609023772993992906776838935911655426025390625 : Int) * 8319088002453175020529473343635928910244654108562769219855218621919184937646186754014564616837856146472057542042445334001 * 1527619324839378956586801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P06LogP5 * (q11EdgeS005G021082P06LogY ^ 2)) = N3.frac (41683421839058888164354291939414045962763522301042764618808479171838106273343185743291755609023772993992906776838935911655426025390625) (12708399597586896973767840837825970881612665924226762317890237612878146296076596272238664461689658914401289772492951487851025545192879647393120801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12708399597586896973767840837825970881612665924226762317890237612878146296076596272238664461689658914401289772492951487851025545192879647393120801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (12708399597586896973767840837825970881612665924226762317890237612878146296076596272238664461689658914401289772492951487851025545192879647393120801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (41683421839058888164354291939414045962763522301042764618808479171838106273343185743291755609023772993992906776838935911655426025390625 : Int) * 12708399597586896973767840837825970881612665924226762317890237612878146296076596272238664461689658914401289772492951487851025545192879647393120801 = (41683421839058888164354291939414045962763522301042764618808479171838106273343185743291755609023772993992906776838935911655426025390625 : Int) * 12708399597586896973767840837825970881612665924226762317890237612878146296076596272238664461689658914401289772492951487851025545192879647393120801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P06LogP5 * (q11EdgeS005G021082P06LogY ^ 2)) = q11EdgeS005G021082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P06LogY ^ 2) 5 q11EdgeS005G021082P06LogP5 q11EdgeS005G021082P06LogP6 q11EdgeS005G021082P06LogP5_exact hBridge19
def q11EdgeS005G021082P06LogPositive : QI := ⟨((243777248003 : Rat) / 1099511627776), ((121888624003 : Rat) / 549755813888)⟩
theorem q11EdgeS005G021082P06LogPositive_exact : logPos q11EdgeS005G021082P06LogArgument q11EdgeS005G021082P06LogK = q11EdgeS005G021082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G021082P06LogArgument q11EdgeS005G021082P06LogK q11EdgeS005G021082P06LogDown q11EdgeS005G021082P06LogUp q11EdgeS005G021082P06LogY q11EdgeS005G021082P06LogH0 q11EdgeS005G021082P06LogP6 q11EdgeS005G021082P06LogPositive
    q11EdgeS005G021082P06LogDown_exact q11EdgeS005G021082P06LogUp_exact q11EdgeS005G021082P06LogY_exact q11EdgeS005G021082P06LogH0_exact q11EdgeS005G021082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P06LogDown = N3.frac (686213168263) (549755813888) := by simp only [q11EdgeS005G021082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G021082P06LogUp = N3.frac (1372426336527) (1099511627776) := by simp only [q11EdgeS005G021082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G021082P06LogY = N3.frac (136457354375) (1235968982151) := by simp only [q11EdgeS005G021082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G021082P06LogH0 = N3.frac (214397225839021492902010999255639143861728114943178721657055899286877918309739567323719994195572689216567937776798538442484) (213523258729631492193589815819988842029612788786444409976283944629259080066252126686373825165504974426116143579089430239359) := by simp only [q11EdgeS005G021082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G021082P06LogP6 = N3.frac (41683421839058888164354291939414045962763522301042764618808479171838106273343185743291755609023772993992906776838935911655426025390625) (12708399597586896973767840837825970881612665924226762317890237612878146296076596272238664461689658914401289772492951487851025545192879647393120801) := by simp only [q11EdgeS005G021082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (686213168263 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G021082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1235968982151 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1235968982151 ≤ (136457354375 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G021082P06LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1235968982151 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (213523258729631492193589815819988842029612788786444409976283944629259080066252126686373825165504974426116143579089430239359 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (263908124757627260709826506905831166523517647557034243904731417092788588242760254665896561090897612357374055331556537260343063528681209 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (136457354375 : Int) * (214397225839021492902010999255639143861728114943178721657055899286877918309739567323719994195572689216567937776798538442484 : Int) * (263908124757627260709826506905831166523517647557034243904731417092788588242760254665896561090897612357374055331556537260343063528681209 : Int) = (29256078223332262560171262075574611871061439380702071810116364068173809886154433152252029591218205508496952206471547813228099743267500 : Int) * 1235968982151 * 213523258729631492193589815819988842029612788786444409976283944629259080066252126686373825165504974426116143579089430239359 := by decide +kernel
  have hBridge21 : (q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogH0) = N3.frac (29256078223332262560171262075574611871061439380702071810116364068173809886154433152252029591218205508496952206471547813228099743267500) (263908124757627260709826506905831166523517647557034243904731417092788588242760254665896561090897612357374055331556537260343063528681209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (263908124757627260709826506905831166523517647557034243904731417092788588242760254665896561090897612357374055331556537260343063528681209 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (263908124757627260709826506905831166523517647557034243904731417092788588242760254665896561090897612357374055331556537260343063528681209 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (29256078223332262560171262075574611871061439380702071810116364068173809886154433152252029591218205508496952206471547813228099743267500 : Int) * (263908124757627260709826506905831166523517647557034243904731417092788588242760254665896561090897612357374055331556537260343063528681209 : Int) = (58512156446664525120342524151149223742122878761404143620232728136347619772308866304504059182436411016993904412943095626456199486535000 : Int) * 1 * 263908124757627260709826506905831166523517647557034243904731417092788588242760254665896561090897612357374055331556537260343063528681209 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogH0)) = N3.frac (58512156446664525120342524151149223742122878761404143620232728136347619772308866304504059182436411016993904412943095626456199486535000) (263908124757627260709826506905831166523517647557034243904731417092788588242760254665896561090897612357374055331556537260343063528681209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1235968982151 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (12708399597586896973767840837825970881612665924226762317890237612878146296076596272238664461689658914401289772492951487851025545192879647393120801 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (15707187715397655048442340387704736290220170823796153113756998480128538447153461379331383012862184062074925755669719608261053085413543308761119296971355822951 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (136457354375 : Int) * (41683421839058888164354291939414045962763522301042764618808479171838106273343185743291755609023772993992906776838935911655426025390625 : Int) * (15707187715397655048442340387704736290220170823796153113756998480128538447153461379331383012862184062074925755669719608261053085413543308761119296971355822951 : Int) = (5688009465455072918736786858228828499793360016956607963618460432606318987870501712963810874156450939240844826283449719994678162038326263427734375 : Int) * 1235968982151 * 12708399597586896973767840837825970881612665924226762317890237612878146296076596272238664461689658914401289772492951487851025545192879647393120801 := by decide +kernel
  have hBridge31 : (q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogP6) = N3.frac (5688009465455072918736786858228828499793360016956607963618460432606318987870501712963810874156450939240844826283449719994678162038326263427734375) (15707187715397655048442340387704736290220170823796153113756998480128538447153461379331383012862184062074925755669719608261053085413543308761119296971355822951) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1235968982151 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1235968982151 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1527619324839378956586801 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (136457354375 : Int) * (136457354375 : Int) * (1527619324839378956586801 : Int) = (18620609563024331640625 : Int) * 1235968982151 * 1235968982151 := by decide +kernel
  have hBridge36 : (q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogY) = N3.frac (18620609563024331640625) (1527619324839378956586801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G021082P06LogY ^ 2) = (q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogY) := pow_two q11EdgeS005G021082P06LogY
  have hBridge38 : (q11EdgeS005G021082P06LogY ^ 2) = N3.frac (18620609563024331640625) (1527619324839378956586801) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1527619324839378956586801 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1527619324839378956586801 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1527619324839378956586801 - (18620609563024331640625 : Int) * 1) * (1527619324839378956586801 : Int) = (1508998715276354624946176 : Int) * 1 * 1527619324839378956586801 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G021082P06LogY ^ 2)) = N3.frac (1508998715276354624946176) (1527619324839378956586801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (15707187715397655048442340387704736290220170823796153113756998480128538447153461379331383012862184062074925755669719608261053085413543308761119296971355822951 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1527619324839378956586801 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (15515728099100705988223671171823038886033025761309378430952500319642381458861970742535681734231305651653491727607222609119437390545126454167490995053528088576 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1508998715276354624946176 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (5688009465455072918736786858228828499793360016956607963618460432606318987870501712963810874156450939240844826283449719994678162038326263427734375 : Int) * 1527619324839378956586801 * (15515728099100705988223671171823038886033025761309378430952500319642381458861970742535681734231305651653491727607222609119437390545126454167490995053528088576 : Int) = (5688009465455072918736786858228828499793360016956607963618460432606318987870501712963810874156450939240844826283449719994678162038326263427734375 : Int) * 15707187715397655048442340387704736290220170823796153113756998480128538447153461379331383012862184062074925755669719608261053085413543308761119296971355822951 * (1508998715276354624946176 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogP6) / ((1 : Rat) - (q11EdgeS005G021082P06LogY ^ 2))) = N3.frac (5688009465455072918736786858228828499793360016956607963618460432606318987870501712963810874156450939240844826283449719994678162038326263427734375) (15515728099100705988223671171823038886033025761309378430952500319642381458861970742535681734231305651653491727607222609119437390545126454167490995053528088576) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (15515728099100705988223671171823038886033025761309378430952500319642381458861970742535681734231305651653491727607222609119437390545126454167490995053528088576 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (7757864049550352994111835585911519443016512880654689215476250159821190729430985371267840867115652825826745863803611304559718695272563227083745497526764044288 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (5688009465455072918736786858228828499793360016956607963618460432606318987870501712963810874156450939240844826283449719994678162038326263427734375 : Int) * (7757864049550352994111835585911519443016512880654689215476250159821190729430985371267840867115652825826745863803611304559718695272563227083745497526764044288 : Int) = (5688009465455072918736786858228828499793360016956607963618460432606318987870501712963810874156450939240844826283449719994678162038326263427734375 : Int) * 1 * 15515728099100705988223671171823038886033025761309378430952500319642381458861970742535681734231305651653491727607222609119437390545126454167490995053528088576 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogP6) / ((1 : Rat) - (q11EdgeS005G021082P06LogY ^ 2)))) = N3.frac (5688009465455072918736786858228828499793360016956607963618460432606318987870501712963810874156450939240844826283449719994678162038326263427734375) (7757864049550352994111835585911519443016512880654689215476250159821190729430985371267840867115652825826745863803611304559718695272563227083745497526764044288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G021082P06LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G021082P06LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G021082P06LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G021082P06LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1372426336527 : Int) * 549755813888 - (686213168263 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G021082P06LogUp - q11EdgeS005G021082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1372426336526 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (686213168263 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1372426336526 : Int) = (1 : Int) * 1099511627776 * (686213168263 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G021082P06LogUp - q11EdgeS005G021082P06LogDown) / q11EdgeS005G021082P06LogDown) = N3.frac (1) (1372426336526) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (263908124757627260709826506905831166523517647557034243904731417092788588242760254665896561090897612357374055331556537260343063528681209 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (7757864049550352994111835585911519443016512880654689215476250159821190729430985371267840867115652825826745863803611304559718695272563227083745497526764044288 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (85336504545053882935230191445026713873181641687201581370238751758033098023740839083946249538272181084094204501839724350156905647998195497921200472794404487168 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((58512156446664525120342524151149223742122878761404143620232728136347619772308866304504059182436411016993904412943095626456199486535000 : Int) * 7757864049550352994111835585911519443016512880654689215476250159821190729430985371267840867115652825826745863803611304559718695272563227083745497526764044288 - (5688009465455072918736786858228828499793360016956607963618460432606318987870501712963810874156450939240844826283449719994678162038326263427734375 : Int) * 263908124757627260709826506905831166523517647557034243904731417092788588242760254665896561090897612357374055331556537260343063528681209) * (85336504545053882935230191445026713873181641687201581370238751758033098023740839083946249538272181084094204501839724350156905647998195497921200472794404487168 : Int) = (18920307622665826072799716698420476301711887125668770189228960065797620735317307807393064166238561821860430338270291213308863365086737549836119981076239241875 : Int) * 263908124757627260709826506905831166523517647557034243904731417092788588242760254665896561090897612357374055331556537260343063528681209 * 7757864049550352994111835585911519443016512880654689215476250159821190729430985371267840867115652825826745863803611304559718695272563227083745497526764044288 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogP6) / ((1 : Rat) - (q11EdgeS005G021082P06LogY ^ 2))))) = N3.frac (18920307622665826072799716698420476301711887125668770189228960065797620735317307807393064166238561821860430338270291213308863365086737549836119981076239241875) (85336504545053882935230191445026713873181641687201581370238751758033098023740839083946249538272181084094204501839724350156905647998195497921200472794404487168) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G021082P06LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (85336504545053882935230191445026713873181641687201581370238751758033098023740839083946249538272181084094204501839724350156905647998195497921200472794404487168 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (85336504545053882935230191445026713873181641687201581370238751758033098023740839083946249538272181084094204501839724350156905647998195497921200472794404487168 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((18920307622665826072799716698420476301711887125668770189228960065797620735317307807393064166238561821860430338270291213308863365086737549836119981076239241875 : Int) * 1 + (0 : Int) * 85336504545053882935230191445026713873181641687201581370238751758033098023740839083946249538272181084094204501839724350156905647998195497921200472794404487168) * (85336504545053882935230191445026713873181641687201581370238751758033098023740839083946249538272181084094204501839724350156905647998195497921200472794404487168 : Int) = (18920307622665826072799716698420476301711887125668770189228960065797620735317307807393064166238561821860430338270291213308863365086737549836119981076239241875 : Int) * 85336504545053882935230191445026713873181641687201581370238751758033098023740839083946249538272181084094204501839724350156905647998195497921200472794404487168 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogP6) / ((1 : Rat) - (q11EdgeS005G021082P06LogY ^ 2))))) + ((q11EdgeS005G021082P06LogK : Rat) * L2.lo)) = N3.frac (18920307622665826072799716698420476301711887125668770189228960065797620735317307807393064166238561821860430338270291213308863365086737549836119981076239241875) (85336504545053882935230191445026713873181641687201581370238751758033098023740839083946249538272181084094204501839724350156905647998195497921200472794404487168) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (263908124757627260709826506905831166523517647557034243904731417092788588242760254665896561090897612357374055331556537260343063528681209 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (7757864049550352994111835585911519443016512880654689215476250159821190729430985371267840867115652825826745863803611304559718695272563227083745497526764044288 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (12190929220721983276461455920718101981883091669600225910034107394004728289105834154849464219753168726299172071691389192879557949714027928274457210399200641024 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((58512156446664525120342524151149223742122878761404143620232728136347619772308866304504059182436411016993904412943095626456199486535000 : Int) * 7757864049550352994111835585911519443016512880654689215476250159821190729430985371267840867115652825826745863803611304559718695272563227083745497526764044288 + (5688009465455072918736786858228828499793360016956607963618460432606318987870501712963810874156450939240844826283449719994678162038326263427734375 : Int) * 263908124757627260709826506905831166523517647557034243904731417092788588242760254665896561090897612357374055331556537260343063528681209) * (12190929220721983276461455920718101981883091669600225910034107394004728289105834154849464219753168726299172071691389192879557949714027928274457210399200641024 : Int) = (2702901088970137468719961186090383658941845907523460587086000777285318123547806689303745029131966523013124608419084257069585608418088638485851879838807056875 : Int) * 263908124757627260709826506905831166523517647557034243904731417092788588242760254665896561090897612357374055331556537260343063528681209 * 7757864049550352994111835585911519443016512880654689215476250159821190729430985371267840867115652825826745863803611304559718695272563227083745497526764044288 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogP6) / ((1 : Rat) - (q11EdgeS005G021082P06LogY ^ 2))))) = N3.frac (2702901088970137468719961186090383658941845907523460587086000777285318123547806689303745029131966523013124608419084257069585608418088638485851879838807056875) (12190929220721983276461455920718101981883091669600225910034107394004728289105834154849464219753168726299172071691389192879557949714027928274457210399200641024) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (12190929220721983276461455920718101981883091669600225910034107394004728289105834154849464219753168726299172071691389192879557949714027928274457210399200641024 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1372426336526 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (85336504545053882935230191445026713873181641687201581370238751758033098023740839083946249538272181084094204501839724350156905647998195497921200472794404487168 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((2702901088970137468719961186090383658941845907523460587086000777285318123547806689303745029131966523013124608419084257069585608418088638485851879838807056875 : Int) * 1372426336526 + (1 : Int) * 12190929220721983276461455920718101981883091669600225910034107394004728289105834154849464219753168726299172071691389192879557949714027928274457210399200641024) * (85336504545053882935230191445026713873181641687201581370238751758033098023740839083946249538272181084094204501839724350156905647998195497921200472794404487168 : Int) = (18920307622853141577861636252967228456551474752175046782670054796278940717693742361616893991721269138288906571803591556675922834568669140245094056279543754093 : Int) * 12190929220721983276461455920718101981883091669600225910034107394004728289105834154849464219753168726299172071691389192879557949714027928274457210399200641024 * 1372426336526 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogP6) / ((1 : Rat) - (q11EdgeS005G021082P06LogY ^ 2))))) + ((q11EdgeS005G021082P06LogUp - q11EdgeS005G021082P06LogDown) / q11EdgeS005G021082P06LogDown)) = N3.frac (18920307622853141577861636252967228456551474752175046782670054796278940717693742361616893991721269138288906571803591556675922834568669140245094056279543754093) (85336504545053882935230191445026713873181641687201581370238751758033098023740839083946249538272181084094204501839724350156905647998195497921200472794404487168) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G021082P06LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (85336504545053882935230191445026713873181641687201581370238751758033098023740839083946249538272181084094204501839724350156905647998195497921200472794404487168 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (85336504545053882935230191445026713873181641687201581370238751758033098023740839083946249538272181084094204501839724350156905647998195497921200472794404487168 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((18920307622853141577861636252967228456551474752175046782670054796278940717693742361616893991721269138288906571803591556675922834568669140245094056279543754093 : Int) * 1 + (0 : Int) * 85336504545053882935230191445026713873181641687201581370238751758033098023740839083946249538272181084094204501839724350156905647998195497921200472794404487168) * (85336504545053882935230191445026713873181641687201581370238751758033098023740839083946249538272181084094204501839724350156905647998195497921200472794404487168 : Int) = (18920307622853141577861636252967228456551474752175046782670054796278940717693742361616893991721269138288906571803591556675922834568669140245094056279543754093 : Int) * 85336504545053882935230191445026713873181641687201581370238751758033098023740839083946249538272181084094204501839724350156905647998195497921200472794404487168 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogP6) / ((1 : Rat) - (q11EdgeS005G021082P06LogY ^ 2))))) + ((q11EdgeS005G021082P06LogUp - q11EdgeS005G021082P06LogDown) / q11EdgeS005G021082P06LogDown)) + ((q11EdgeS005G021082P06LogK : Rat) * L2.hi)) = N3.frac (18920307622853141577861636252967228456551474752175046782670054796278940717693742361616893991721269138288906571803591556675922834568669140245094056279543754093) (85336504545053882935230191445026713873181641687201581370238751758033098023740839083946249538272181084094204501839724350156905647998195497921200472794404487168) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (85336504545053882935230191445026713873181641687201581370238751758033098023740839083946249538272181084094204501839724350156905647998195497921200472794404487168 : Nat) := by decide +kernel
  have hInt113 : (243777248003 : Int) * 85336504545053882935230191445026713873181641687201581370238751758033098023740839083946249538272181084094204501839724350156905647998195497921200472794404487168 ≤ (18920307622665826072799716698420476301711887125668770189228960065797620735317307807393064166238561821860430338270291213308863365086737549836119981076239241875 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (18920307622665826072799716698420476301711887125668770189228960065797620735317307807393064166238561821860430338270291213308863365086737549836119981076239241875 : Int) * 1099511627776 < ((243777248003 : Int)+1) * 85336504545053882935230191445026713873181641687201581370238751758033098023740839083946249538272181084094204501839724350156905647998195497921200472794404487168 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogP6) / ((1 : Rat) - (q11EdgeS005G021082P06LogY ^ 2))))) + ((q11EdgeS005G021082P06LogK : Rat) * L2.lo))) = N3.frac (243777248003) 1099511627776 := root129_rdn_cert (243777248003 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (85336504545053882935230191445026713873181641687201581370238751758033098023740839083946249538272181084094204501839724350156905647998195497921200472794404487168 : Nat) := by decide +kernel
  have hInt117 : ((243777248006 : Int)-1) * 85336504545053882935230191445026713873181641687201581370238751758033098023740839083946249538272181084094204501839724350156905647998195497921200472794404487168 < (18920307622853141577861636252967228456551474752175046782670054796278940717693742361616893991721269138288906571803591556675922834568669140245094056279543754093 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (18920307622853141577861636252967228456551474752175046782670054796278940717693742361616893991721269138288906571803591556675922834568669140245094056279543754093 : Int) * 1099511627776 ≤ (243777248006 : Int) * 85336504545053882935230191445026713873181641687201581370238751758033098023740839083946249538272181084094204501839724350156905647998195497921200472794404487168 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogP6) / ((1 : Rat) - (q11EdgeS005G021082P06LogY ^ 2))))) + ((q11EdgeS005G021082P06LogUp - q11EdgeS005G021082P06LogDown) / q11EdgeS005G021082P06LogDown)) + ((q11EdgeS005G021082P06LogK : Rat) * L2.hi))) = N3.frac (243777248006) 1099511627776 := root129_rup_cert (243777248006 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G021082P06LogPositive.lo = N3.frac (243777248003) (1099511627776) := by simp only [q11EdgeS005G021082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G021082P06LogPositive.hi = N3.frac (121888624003) (549755813888) := by simp only [q11EdgeS005G021082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (243777248003 : Int) * 1099511627776 = (243777248003 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogP6) / ((1 : Rat) - (q11EdgeS005G021082P06LogY ^ 2))))) + ((q11EdgeS005G021082P06LogK : Rat) * L2.lo))) = q11EdgeS005G021082P06LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (243777248006 : Int) * 549755813888 = (121888624003 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G021082P06LogY * q11EdgeS005G021082P06LogP6) / ((1 : Rat) - (q11EdgeS005G021082P06LogY ^ 2))))) + ((q11EdgeS005G021082P06LogUp - q11EdgeS005G021082P06LogDown) / q11EdgeS005G021082P06LogDown)) + ((q11EdgeS005G021082P06LogK : Rat) * L2.hi))) = q11EdgeS005G021082P06LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G021082P06LogValue : QI := ⟨((243777248003 : Rat) / 1099511627776), ((121888624003 : Rat) / 549755813888)⟩
theorem q11EdgeS005G021082P06LogValue_exact : logI q11EdgeS005G021082P06LogArgument = q11EdgeS005G021082P06LogValue := by
  refine q11LogI082_exact q11EdgeS005G021082P06LogArgument q11EdgeS005G021082P06LogK q11EdgeS005G021082P06LogPositive q11EdgeS005G021082P06LogValue q11EdgeS005G021082P06LogK_exact q11EdgeS005G021082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P06LogArgument = N3.frac (843121959510567912566002778239402730914693921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (675462408030653980970098047889188498025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 675462408030653980970098047889188498025000000 < (843121959510567912566002778239402730914693921 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G021082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082P06LogPositive.lo = N3.frac (243777248003) (1099511627776) := by simp only [q11EdgeS005G021082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G021082P06LogPositive.hi = N3.frac (121888624003) (549755813888) := by simp only [q11EdgeS005G021082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G021082P06LogValue.lo = N3.frac (243777248003) (1099511627776) := by simp only [q11EdgeS005G021082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G021082P06LogValue.hi = N3.frac (121888624003) (549755813888) := by simp only [q11EdgeS005G021082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (243777248003 : Int) * 1099511627776 = (243777248003 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G021082P06LogPositive.lo = q11EdgeS005G021082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (121888624003 : Int) * 549755813888 = (121888624003 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G021082P06LogPositive.hi = q11EdgeS005G021082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G021082P06AtanMagnitude : Rat := ((17110306514113327705839 : Rat) / 23459739352850000000000)
def q11EdgeS005G021082P06AtanReduced : Rat := ((17110306514113327705839 : Rat) / 23459739352850000000000)
def q11EdgeS005G021082P06AtanRatio : Rat := ((-1937992002096689176644 : Rat) / 145169876953739983117517)
def q11EdgeS005G021082P06AtanDown : Rat := ((-14678284405 : Rat) / 1099511627776)
def q11EdgeS005G021082P06AtanUp : Rat := ((-3669571101 : Rat) / 274877906944)
def q11EdgeS005G021082P06AtanIndex : Nat := 3
theorem q11EdgeS005G021082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G021082P06AtanArgument = q11EdgeS005G021082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS005G021082P06AtanArgument = N3.frac (-17110306514113327705839) (23459739352850000000000) := by simp only [q11EdgeS005G021082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-17110306514113327705839 : Int) * 1 < (0 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G021082P06AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G021082P06AtanArgument) = N3.frac (17110306514113327705839) (23459739352850000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-17110306514113327705839) (23459739352850000000000))
  have hBridge8 : q11EdgeS005G021082P06AtanMagnitude = N3.frac (17110306514113327705839) (23459739352850000000000) := by simp only [q11EdgeS005G021082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (17110306514113327705839 : Int) * 23459739352850000000000 = (17110306514113327705839 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G021082P06AtanArgument) = q11EdgeS005G021082P06AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G021082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS005G021082P06AtanMagnitude = q11EdgeS005G021082P06AtanReduced := by
  have hBridge1 : q11EdgeS005G021082P06AtanMagnitude = N3.frac (17110306514113327705839) (23459739352850000000000) := by simp only [q11EdgeS005G021082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (17110306514113327705839 : Int) * 1 ≤ (1 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G021082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G021082P06AtanReduced = N3.frac (17110306514113327705839) (23459739352850000000000) := by simp only [q11EdgeS005G021082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (17110306514113327705839 : Int) * 23459739352850000000000 = (17110306514113327705839 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G021082P06AtanMagnitude = q11EdgeS005G021082P06AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G021082P06AtanIndex_exact : atIdx q11EdgeS005G021082P06AtanReduced = q11EdgeS005G021082P06AtanIndex := by
  have hBridge1 : q11EdgeS005G021082P06AtanReduced = N3.frac (17110306514113327705839) (23459739352850000000000) := by simp only [q11EdgeS005G021082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 23459739352850000000000 ≤ (17110306514113327705839 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G021082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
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
  have hInt24 : (3 : Int) * 23459739352850000000000 ≤ (17110306514113327705839 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G021082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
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
  have hInt36 : (5 : Int) * 23459739352850000000000 ≤ (17110306514113327705839 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G021082P06AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G021082P06AtanIndex]
theorem q11EdgeS005G021082P06AtanRatio_exact : (q11EdgeS005G021082P06AtanReduced - (q11EdgeS005G021082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS005G021082P06AtanReduced * ((q11EdgeS005G021082P06AtanIndex : Rat) / 4)) = q11EdgeS005G021082P06AtanRatio := by
  have hBridge1 : q11EdgeS005G021082P06AtanReduced = N3.frac (17110306514113327705839) (23459739352850000000000) := by simp only [q11EdgeS005G021082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G021082P06AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G021082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G021082P06AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G021082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((17110306514113327705839 : Int) * 4 - (3 : Int) * 23459739352850000000000) * (23459739352850000000000 : Int) = (-484498000524172294161 : Int) * 23459739352850000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G021082P06AtanReduced - ((q11EdgeS005G021082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-484498000524172294161) (23459739352850000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (93838957411400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (17110306514113327705839 : Int) * (3 : Int) * (93838957411400000000000 : Int) = (51330919542339983117517 : Int) * 23459739352850000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082P06AtanReduced * ((q11EdgeS005G021082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (51330919542339983117517) (93838957411400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (93838957411400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (93838957411400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 93838957411400000000000 + (51330919542339983117517 : Int) * 1) * (93838957411400000000000 : Int) = (145169876953739983117517 : Int) * 1 * 93838957411400000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G021082P06AtanReduced * ((q11EdgeS005G021082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (145169876953739983117517) (93838957411400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (93838957411400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (145169876953739983117517 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (145169876953739983117517 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-484498000524172294161 : Int) * 93838957411400000000000 * (145169876953739983117517 : Int) = (-1937992002096689176644 : Int) * 23459739352850000000000 * (145169876953739983117517 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G021082P06AtanReduced - ((q11EdgeS005G021082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G021082P06AtanReduced * ((q11EdgeS005G021082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1937992002096689176644) (145169876953739983117517) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G021082P06AtanRatio = N3.frac (-1937992002096689176644) (145169876953739983117517) := by simp only [q11EdgeS005G021082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (145169876953739983117517 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (145169876953739983117517 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-1937992002096689176644 : Int) * 145169876953739983117517 = (-1937992002096689176644 : Int) * 145169876953739983117517 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G021082P06AtanReduced - ((q11EdgeS005G021082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G021082P06AtanReduced * ((q11EdgeS005G021082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G021082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G021082P06AtanDown_exact : rdn q11EdgeS005G021082P06AtanRatio = q11EdgeS005G021082P06AtanDown := by
  have hBridge1 : q11EdgeS005G021082P06AtanRatio = N3.frac (-1937992002096689176644) (145169876953739983117517) := by simp only [q11EdgeS005G021082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (145169876953739983117517 : Nat) := by decide +kernel
  have hInt3 : (-14678284405 : Int) * 145169876953739983117517 ≤ (-1937992002096689176644 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1937992002096689176644 : Int) * 1099511627776 < ((-14678284405 : Int)+1) * 145169876953739983117517 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G021082P06AtanRatio) = N3.frac (-14678284405) 1099511627776 := root129_rdn_cert (-14678284405 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G021082P06AtanDown = N3.frac (-14678284405) (1099511627776) := by simp only [q11EdgeS005G021082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-14678284405 : Int) * 1099511627776 = (-14678284405 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G021082P06AtanRatio) = q11EdgeS005G021082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G021082P06AtanUp_exact : rup q11EdgeS005G021082P06AtanRatio = q11EdgeS005G021082P06AtanUp := by
  have hBridge1 : q11EdgeS005G021082P06AtanRatio = N3.frac (-1937992002096689176644) (145169876953739983117517) := by simp only [q11EdgeS005G021082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (145169876953739983117517 : Nat) := by decide +kernel
  have hInt3 : ((-14678284404 : Int)-1) * 145169876953739983117517 < (-1937992002096689176644 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1937992002096689176644 : Int) * 1099511627776 ≤ (-14678284404 : Int) * 145169876953739983117517 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G021082P06AtanRatio) = N3.frac (-14678284404) 1099511627776 := root129_rup_cert (-14678284404 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G021082P06AtanUp = N3.frac (-3669571101) (274877906944) := by simp only [q11EdgeS005G021082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-14678284404 : Int) * 274877906944 = (-3669571101 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G021082P06AtanRatio) = q11EdgeS005G021082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G021082P06AtanH0 : Rat := ((1789392870045102855194375716834357397212105684842390110237810388989953402691753581273816870188511744693476430379117039440793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS005G021082P06AtanH1 : Rat := ((493360251041381986703338031554812140420828539124660373467886017048139078795485337892901972934740191 : Rat) / (693 * 2 ^ 320))
def q11EdgeS005G021082P06AtanH2 : Rat := ((1224269170161576889929871562765524829701610396775411694000320476610172874893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G021082P06AtanH3 : Rat := ((144668609174716116731066255895025525251251318397199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G021082P06AtanH4 : Rat := ((13296244947463254325931711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G021082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G021082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G021082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G021082P06AtanP1 : Rat := ((215452033074066204025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G021082P06AtanP2 : Rat := ((46419578555748517473043868228672926200625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G021082P06AtanP3 : Rat := ((10001192574277343902367908639801435423983726427594259332515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G021082P06AtanP4 : Rat := ((2154777273293307619305060150811355180343604169341651532185695212156487597750390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G021082P06AtanP5 : Rat := ((464251144352835905025840562478128686935002258906005150197272379290801122844655957342753188054697265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G021082P06AtanP6 : Rat := ((100023852907780285029689137448765773633392614467624394740440735925162145158613529965368828701095895560125666160390869140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G021082P06AtanH6_exact : hsum (-q11EdgeS005G021082P06AtanDown ^ 2) 6 0 = q11EdgeS005G021082P06AtanH6 := by
  have hBridge1 : q11EdgeS005G021082P06AtanDown = N3.frac (-14678284405) (1099511627776) := by simp only [q11EdgeS005G021082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14678284405 : Int) * (-14678284405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (215452033074066204025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082P06AtanDown * q11EdgeS005G021082P06AtanDown) = N3.frac (215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P06AtanDown ^ 2) = (q11EdgeS005G021082P06AtanDown * q11EdgeS005G021082P06AtanDown) := pow_two q11EdgeS005G021082P06AtanDown
  have hBridge8 : (q11EdgeS005G021082P06AtanDown ^ 2) = N3.frac (215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P06AtanDown ^ 2)) = N3.frac (-215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G021082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G021082P06AtanH5_exact : hsum (-q11EdgeS005G021082P06AtanDown ^ 2) 5 1 = q11EdgeS005G021082P06AtanH5 := by
  have hBridge1 : q11EdgeS005G021082P06AtanDown = N3.frac (-14678284405) (1099511627776) := by simp only [q11EdgeS005G021082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14678284405 : Int) * (-14678284405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (215452033074066204025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082P06AtanDown * q11EdgeS005G021082P06AtanDown) = N3.frac (215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P06AtanDown ^ 2) = (q11EdgeS005G021082P06AtanDown * q11EdgeS005G021082P06AtanDown) := pow_two q11EdgeS005G021082P06AtanDown
  have hBridge8 : (q11EdgeS005G021082P06AtanDown ^ 2) = N3.frac (215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P06AtanDown ^ 2)) = N3.frac (-215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-215452033074066204025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P06AtanDown ^ 2)) * q11EdgeS005G021082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G021082P06AtanDown ^ 2)) * q11EdgeS005G021082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G021082P06AtanDown ^ 2)) * q11EdgeS005G021082P06AtanH6)) = q11EdgeS005G021082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P06AtanDown ^ 2) 5 0 q11EdgeS005G021082P06AtanH6 q11EdgeS005G021082P06AtanH5 q11EdgeS005G021082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_39bf70cbc235e3c6 : q11EdgeS005G021082P06AtanH4 = N3.frac (13296244947463254325931711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G021082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P06AtanH4_exact : hsum (-q11EdgeS005G021082P06AtanDown ^ 2) 4 2 = q11EdgeS005G021082P06AtanH4 := by
  have hBridge1 : q11EdgeS005G021082P06AtanDown = N3.frac (-14678284405) (1099511627776) := by simp only [q11EdgeS005G021082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14678284405 : Int) * (-14678284405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (215452033074066204025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082P06AtanDown * q11EdgeS005G021082P06AtanDown) = N3.frac (215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P06AtanDown ^ 2) = (q11EdgeS005G021082P06AtanDown * q11EdgeS005G021082P06AtanDown) := pow_two q11EdgeS005G021082P06AtanDown
  have hBridge8 : (q11EdgeS005G021082P06AtanDown ^ 2) = N3.frac (215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P06AtanDown ^ 2)) = N3.frac (-215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P06AtanH4 = N3.frac (13296244947463254325931711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_39bf70cbc235e3c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-215452033074066204025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-215452033074066204025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P06AtanDown ^ 2)) * q11EdgeS005G021082P06AtanH5) = N3.frac (-215452033074066204025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-215452033074066204025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296244947463254325931711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G021082P06AtanDown ^ 2)) * q11EdgeS005G021082P06AtanH5)) = N3.frac (13296244947463254325931711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296244947463254325931711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296244947463254325931711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G021082P06AtanDown ^ 2)) * q11EdgeS005G021082P06AtanH5)) = q11EdgeS005G021082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P06AtanDown ^ 2) 4 1 q11EdgeS005G021082P06AtanH5 q11EdgeS005G021082P06AtanH4 q11EdgeS005G021082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_51ce3adaf7558984 : q11EdgeS005G021082P06AtanH3 = N3.frac (144668609174716116731066255895025525251251318397199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G021082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P06AtanH3_exact : hsum (-q11EdgeS005G021082P06AtanDown ^ 2) 3 3 = q11EdgeS005G021082P06AtanH3 := by
  have hBridge1 : q11EdgeS005G021082P06AtanDown = N3.frac (-14678284405) (1099511627776) := by simp only [q11EdgeS005G021082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14678284405 : Int) * (-14678284405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (215452033074066204025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082P06AtanDown * q11EdgeS005G021082P06AtanDown) = N3.frac (215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P06AtanDown ^ 2) = (q11EdgeS005G021082P06AtanDown * q11EdgeS005G021082P06AtanDown) := pow_two q11EdgeS005G021082P06AtanDown
  have hBridge8 : (q11EdgeS005G021082P06AtanDown ^ 2) = N3.frac (215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P06AtanDown ^ 2)) = N3.frac (-215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P06AtanH3 = N3.frac (144668609174716116731066255895025525251251318397199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_51ce3adaf7558984
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P06AtanH4 = N3.frac (13296244947463254325931711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_39bf70cbc235e3c6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-215452033074066204025 : Int) * (13296244947463254325931711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-2864703006181738728363220555213384955143336775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P06AtanDown ^ 2)) * q11EdgeS005G021082P06AtanH4) = N3.frac (-2864703006181738728363220555213384955143336775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-2864703006181738728363220555213384955143336775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144668609174716116731066255895025525251251318397199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G021082P06AtanDown ^ 2)) * q11EdgeS005G021082P06AtanH4)) = N3.frac (144668609174716116731066255895025525251251318397199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144668609174716116731066255895025525251251318397199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144668609174716116731066255895025525251251318397199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G021082P06AtanDown ^ 2)) * q11EdgeS005G021082P06AtanH4)) = q11EdgeS005G021082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P06AtanDown ^ 2) 3 2 q11EdgeS005G021082P06AtanH4 q11EdgeS005G021082P06AtanH3 q11EdgeS005G021082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1910282da31171df : q11EdgeS005G021082P06AtanH2 = N3.frac (1224269170161576889929871562765524829701610396775411694000320476610172874893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G021082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P06AtanH2_exact : hsum (-q11EdgeS005G021082P06AtanDown ^ 2) 2 4 = q11EdgeS005G021082P06AtanH2 := by
  have hBridge1 : q11EdgeS005G021082P06AtanDown = N3.frac (-14678284405) (1099511627776) := by simp only [q11EdgeS005G021082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14678284405 : Int) * (-14678284405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (215452033074066204025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082P06AtanDown * q11EdgeS005G021082P06AtanDown) = N3.frac (215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P06AtanDown ^ 2) = (q11EdgeS005G021082P06AtanDown * q11EdgeS005G021082P06AtanDown) := pow_two q11EdgeS005G021082P06AtanDown
  have hBridge8 : (q11EdgeS005G021082P06AtanDown ^ 2) = N3.frac (215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P06AtanDown ^ 2)) = N3.frac (-215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P06AtanH2 = N3.frac (1224269170161576889929871562765524829701610396775411694000320476610172874893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1910282da31171df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P06AtanH3 = N3.frac (144668609174716116731066255895025525251251318397199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_51ce3adaf7558984
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-215452033074066204025 : Int) * (144668609174716116731066255895025525251251318397199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-31169145968690094270721049863540353367188751878448795590524177122525975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P06AtanDown ^ 2)) * q11EdgeS005G021082P06AtanH3) = N3.frac (-31169145968690094270721049863540353367188751878448795590524177122525975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-31169145968690094270721049863540353367188751878448795590524177122525975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224269170161576889929871562765524829701610396775411694000320476610172874893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G021082P06AtanDown ^ 2)) * q11EdgeS005G021082P06AtanH3)) = N3.frac (1224269170161576889929871562765524829701610396775411694000320476610172874893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224269170161576889929871562765524829701610396775411694000320476610172874893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224269170161576889929871562765524829701610396775411694000320476610172874893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G021082P06AtanDown ^ 2)) * q11EdgeS005G021082P06AtanH3)) = q11EdgeS005G021082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P06AtanDown ^ 2) 2 3 q11EdgeS005G021082P06AtanH3 q11EdgeS005G021082P06AtanH2 q11EdgeS005G021082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ff8e8bfe99f86e1f : q11EdgeS005G021082P06AtanH1 = N3.frac (493360251041381986703338031554812140420828539124660373467886017048139078795485337892901972934740191) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G021082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P06AtanH1_exact : hsum (-q11EdgeS005G021082P06AtanDown ^ 2) 1 5 = q11EdgeS005G021082P06AtanH1 := by
  have hBridge1 : q11EdgeS005G021082P06AtanDown = N3.frac (-14678284405) (1099511627776) := by simp only [q11EdgeS005G021082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14678284405 : Int) * (-14678284405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (215452033074066204025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082P06AtanDown * q11EdgeS005G021082P06AtanDown) = N3.frac (215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P06AtanDown ^ 2) = (q11EdgeS005G021082P06AtanDown * q11EdgeS005G021082P06AtanDown) := pow_two q11EdgeS005G021082P06AtanDown
  have hBridge8 : (q11EdgeS005G021082P06AtanDown ^ 2) = N3.frac (215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P06AtanDown ^ 2)) = N3.frac (-215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P06AtanH1 = N3.frac (493360251041381986703338031554812140420828539124660373467886017048139078795485337892901972934740191) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ff8e8bfe99f86e1f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P06AtanH2 = N3.frac (1224269170161576889929871562765524829701610396775411694000320476610172874893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1910282da31171df
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-215452033074066204025 : Int) * (1224269170161576889929871562765524829701610396775411694000320476610172874893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-52754256348242329911982570354398052396205539726416389880594358793677859842629162402269147608865 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P06AtanDown ^ 2)) * q11EdgeS005G021082P06AtanH2) = N3.frac (-52754256348242329911982570354398052396205539726416389880594358793677859842629162402269147608865) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-52754256348242329911982570354398052396205539726416389880594358793677859842629162402269147608865 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493360251041381986703338031554812140420828539124660373467886017048139078795485337892901972934740191 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G021082P06AtanDown ^ 2)) * q11EdgeS005G021082P06AtanH2)) = N3.frac (493360251041381986703338031554812140420828539124660373467886017048139078795485337892901972934740191) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493360251041381986703338031554812140420828539124660373467886017048139078795485337892901972934740191 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493360251041381986703338031554812140420828539124660373467886017048139078795485337892901972934740191 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G021082P06AtanDown ^ 2)) * q11EdgeS005G021082P06AtanH2)) = q11EdgeS005G021082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P06AtanDown ^ 2) 1 4 q11EdgeS005G021082P06AtanH2 q11EdgeS005G021082P06AtanH1 q11EdgeS005G021082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5c3eed6b159c0474 : q11EdgeS005G021082P06AtanH0 = N3.frac (1789392870045102855194375716834357397212105684842390110237810388989953402691753581273816870188511744693476430379117039440793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G021082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P06AtanH0_exact : hsum (-q11EdgeS005G021082P06AtanDown ^ 2) 0 6 = q11EdgeS005G021082P06AtanH0 := by
  have hBridge1 : q11EdgeS005G021082P06AtanDown = N3.frac (-14678284405) (1099511627776) := by simp only [q11EdgeS005G021082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14678284405 : Int) * (-14678284405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (215452033074066204025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082P06AtanDown * q11EdgeS005G021082P06AtanDown) = N3.frac (215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P06AtanDown ^ 2) = (q11EdgeS005G021082P06AtanDown * q11EdgeS005G021082P06AtanDown) := pow_two q11EdgeS005G021082P06AtanDown
  have hBridge8 : (q11EdgeS005G021082P06AtanDown ^ 2) = N3.frac (215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P06AtanDown ^ 2)) = N3.frac (-215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P06AtanH0 = N3.frac (1789392870045102855194375716834357397212105684842390110237810388989953402691753581273816870188511744693476430379117039440793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5c3eed6b159c0474
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P06AtanH1 = N3.frac (493360251041381986703338031554812140420828539124660373467886017048139078795485337892901972934740191) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ff8e8bfe99f86e1f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-215452033074066204025 : Int) * (493360251041381986703338031554812140420828539124660373467886017048139078795485337892901972934740191 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-106295469124797437176269363729831698380429588261784153836545092715399365917366604527359634623772491604467797996973468775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P06AtanDown ^ 2)) * q11EdgeS005G021082P06AtanH1) = N3.frac (-106295469124797437176269363729831698380429588261784153836545092715399365917366604527359634623772491604467797996973468775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-106295469124797437176269363729831698380429588261784153836545092715399365917366604527359634623772491604467797996973468775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789392870045102855194375716834357397212105684842390110237810388989953402691753581273816870188511744693476430379117039440793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G021082P06AtanDown ^ 2)) * q11EdgeS005G021082P06AtanH1)) = N3.frac (1789392870045102855194375716834357397212105684842390110237810388989953402691753581273816870188511744693476430379117039440793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789392870045102855194375716834357397212105684842390110237810388989953402691753581273816870188511744693476430379117039440793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789392870045102855194375716834357397212105684842390110237810388989953402691753581273816870188511744693476430379117039440793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G021082P06AtanDown ^ 2)) * q11EdgeS005G021082P06AtanH1)) = q11EdgeS005G021082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P06AtanDown ^ 2) 0 5 q11EdgeS005G021082P06AtanH1 q11EdgeS005G021082P06AtanH0 q11EdgeS005G021082P06AtanH1_exact hBridge33
theorem q11EdgeS005G021082P06AtanP0_exact : (q11EdgeS005G021082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G021082P06AtanP0 := by
  have hBridge1 : q11EdgeS005G021082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G021082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d425c1b737709ecb : q11EdgeS005G021082P06AtanP1 = N3.frac (215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G021082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P06AtanP1_exact : (q11EdgeS005G021082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G021082P06AtanP1 := by
  have hBridge1 : q11EdgeS005G021082P06AtanP1 = N3.frac (215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d425c1b737709ecb
  have hBridge2 : q11EdgeS005G021082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P06AtanDown = N3.frac (-14678284405) (1099511627776) := by simp only [q11EdgeS005G021082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14678284405 : Int) * (-14678284405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (215452033074066204025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082P06AtanDown * q11EdgeS005G021082P06AtanDown) = N3.frac (215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P06AtanDown ^ 2) = (q11EdgeS005G021082P06AtanDown * q11EdgeS005G021082P06AtanDown) := pow_two q11EdgeS005G021082P06AtanDown
  have hBridge10 : (q11EdgeS005G021082P06AtanDown ^ 2) = N3.frac (215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (215452033074066204025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (215452033074066204025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P06AtanP0 * (q11EdgeS005G021082P06AtanDown ^ 2)) = N3.frac (215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (215452033074066204025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (215452033074066204025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P06AtanP0 * (q11EdgeS005G021082P06AtanDown ^ 2)) = q11EdgeS005G021082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P06AtanDown ^ 2) 0 q11EdgeS005G021082P06AtanP0 q11EdgeS005G021082P06AtanP1 q11EdgeS005G021082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1b51e886fbaddf44 : q11EdgeS005G021082P06AtanP2 = N3.frac (46419578555748517473043868228672926200625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G021082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P06AtanP2_exact : (q11EdgeS005G021082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G021082P06AtanP2 := by
  have hBridge1 : q11EdgeS005G021082P06AtanP2 = N3.frac (46419578555748517473043868228672926200625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1b51e886fbaddf44
  have hBridge2 : q11EdgeS005G021082P06AtanP1 = N3.frac (215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d425c1b737709ecb
  have hBridge3 : q11EdgeS005G021082P06AtanDown = N3.frac (-14678284405) (1099511627776) := by simp only [q11EdgeS005G021082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14678284405 : Int) * (-14678284405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (215452033074066204025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082P06AtanDown * q11EdgeS005G021082P06AtanDown) = N3.frac (215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P06AtanDown ^ 2) = (q11EdgeS005G021082P06AtanDown * q11EdgeS005G021082P06AtanDown) := pow_two q11EdgeS005G021082P06AtanDown
  have hBridge10 : (q11EdgeS005G021082P06AtanDown ^ 2) = N3.frac (215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (215452033074066204025 : Int) * (215452033074066204025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (46419578555748517473043868228672926200625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P06AtanP1 * (q11EdgeS005G021082P06AtanDown ^ 2)) = N3.frac (46419578555748517473043868228672926200625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46419578555748517473043868228672926200625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (46419578555748517473043868228672926200625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P06AtanP1 * (q11EdgeS005G021082P06AtanDown ^ 2)) = q11EdgeS005G021082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P06AtanDown ^ 2) 1 q11EdgeS005G021082P06AtanP1 q11EdgeS005G021082P06AtanP2 q11EdgeS005G021082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fb6e898ded48075a : q11EdgeS005G021082P06AtanP3 = N3.frac (10001192574277343902367908639801435423983726427594259332515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G021082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P06AtanP3_exact : (q11EdgeS005G021082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G021082P06AtanP3 := by
  have hBridge1 : q11EdgeS005G021082P06AtanP3 = N3.frac (10001192574277343902367908639801435423983726427594259332515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fb6e898ded48075a
  have hBridge2 : q11EdgeS005G021082P06AtanP2 = N3.frac (46419578555748517473043868228672926200625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1b51e886fbaddf44
  have hBridge3 : q11EdgeS005G021082P06AtanDown = N3.frac (-14678284405) (1099511627776) := by simp only [q11EdgeS005G021082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14678284405 : Int) * (-14678284405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (215452033074066204025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082P06AtanDown * q11EdgeS005G021082P06AtanDown) = N3.frac (215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P06AtanDown ^ 2) = (q11EdgeS005G021082P06AtanDown * q11EdgeS005G021082P06AtanDown) := pow_two q11EdgeS005G021082P06AtanDown
  have hBridge10 : (q11EdgeS005G021082P06AtanDown ^ 2) = N3.frac (215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46419578555748517473043868228672926200625 : Int) * (215452033074066204025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (10001192574277343902367908639801435423983726427594259332515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P06AtanP2 * (q11EdgeS005G021082P06AtanDown ^ 2)) = N3.frac (10001192574277343902367908639801435423983726427594259332515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10001192574277343902367908639801435423983726427594259332515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (10001192574277343902367908639801435423983726427594259332515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P06AtanP2 * (q11EdgeS005G021082P06AtanDown ^ 2)) = q11EdgeS005G021082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P06AtanDown ^ 2) 2 q11EdgeS005G021082P06AtanP2 q11EdgeS005G021082P06AtanP3 q11EdgeS005G021082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_45d9e764210f0776 : q11EdgeS005G021082P06AtanP4 = N3.frac (2154777273293307619305060150811355180343604169341651532185695212156487597750390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G021082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P06AtanP4_exact : (q11EdgeS005G021082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G021082P06AtanP4 := by
  have hBridge1 : q11EdgeS005G021082P06AtanP4 = N3.frac (2154777273293307619305060150811355180343604169341651532185695212156487597750390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_45d9e764210f0776
  have hBridge2 : q11EdgeS005G021082P06AtanP3 = N3.frac (10001192574277343902367908639801435423983726427594259332515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fb6e898ded48075a
  have hBridge3 : q11EdgeS005G021082P06AtanDown = N3.frac (-14678284405) (1099511627776) := by simp only [q11EdgeS005G021082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14678284405 : Int) * (-14678284405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (215452033074066204025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082P06AtanDown * q11EdgeS005G021082P06AtanDown) = N3.frac (215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P06AtanDown ^ 2) = (q11EdgeS005G021082P06AtanDown * q11EdgeS005G021082P06AtanDown) := pow_two q11EdgeS005G021082P06AtanDown
  have hBridge10 : (q11EdgeS005G021082P06AtanDown ^ 2) = N3.frac (215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10001192574277343902367908639801435423983726427594259332515625 : Int) * (215452033074066204025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2154777273293307619305060150811355180343604169341651532185695212156487597750390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P06AtanP3 * (q11EdgeS005G021082P06AtanDown ^ 2)) = N3.frac (2154777273293307619305060150811355180343604169341651532185695212156487597750390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2154777273293307619305060150811355180343604169341651532185695212156487597750390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2154777273293307619305060150811355180343604169341651532185695212156487597750390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P06AtanP3 * (q11EdgeS005G021082P06AtanDown ^ 2)) = q11EdgeS005G021082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P06AtanDown ^ 2) 3 q11EdgeS005G021082P06AtanP3 q11EdgeS005G021082P06AtanP4 q11EdgeS005G021082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f3ca9fc40f107458 : q11EdgeS005G021082P06AtanP5 = N3.frac (464251144352835905025840562478128686935002258906005150197272379290801122844655957342753188054697265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G021082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P06AtanP5_exact : (q11EdgeS005G021082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G021082P06AtanP5 := by
  have hBridge1 : q11EdgeS005G021082P06AtanP5 = N3.frac (464251144352835905025840562478128686935002258906005150197272379290801122844655957342753188054697265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f3ca9fc40f107458
  have hBridge2 : q11EdgeS005G021082P06AtanP4 = N3.frac (2154777273293307619305060150811355180343604169341651532185695212156487597750390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_45d9e764210f0776
  have hBridge3 : q11EdgeS005G021082P06AtanDown = N3.frac (-14678284405) (1099511627776) := by simp only [q11EdgeS005G021082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14678284405 : Int) * (-14678284405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (215452033074066204025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082P06AtanDown * q11EdgeS005G021082P06AtanDown) = N3.frac (215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P06AtanDown ^ 2) = (q11EdgeS005G021082P06AtanDown * q11EdgeS005G021082P06AtanDown) := pow_two q11EdgeS005G021082P06AtanDown
  have hBridge10 : (q11EdgeS005G021082P06AtanDown ^ 2) = N3.frac (215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2154777273293307619305060150811355180343604169341651532185695212156487597750390625 : Int) * (215452033074066204025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (464251144352835905025840562478128686935002258906005150197272379290801122844655957342753188054697265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P06AtanP4 * (q11EdgeS005G021082P06AtanDown ^ 2)) = N3.frac (464251144352835905025840562478128686935002258906005150197272379290801122844655957342753188054697265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (464251144352835905025840562478128686935002258906005150197272379290801122844655957342753188054697265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (464251144352835905025840562478128686935002258906005150197272379290801122844655957342753188054697265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P06AtanP4 * (q11EdgeS005G021082P06AtanDown ^ 2)) = q11EdgeS005G021082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P06AtanDown ^ 2) 4 q11EdgeS005G021082P06AtanP4 q11EdgeS005G021082P06AtanP5 q11EdgeS005G021082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_492e1f35561e6273 : q11EdgeS005G021082P06AtanP6 = N3.frac (100023852907780285029689137448765773633392614467624394740440735925162145158613529965368828701095895560125666160390869140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G021082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P06AtanP6_exact : (q11EdgeS005G021082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G021082P06AtanP6 := by
  have hBridge1 : q11EdgeS005G021082P06AtanP6 = N3.frac (100023852907780285029689137448765773633392614467624394740440735925162145158613529965368828701095895560125666160390869140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_492e1f35561e6273
  have hBridge2 : q11EdgeS005G021082P06AtanP5 = N3.frac (464251144352835905025840562478128686935002258906005150197272379290801122844655957342753188054697265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f3ca9fc40f107458
  have hBridge3 : q11EdgeS005G021082P06AtanDown = N3.frac (-14678284405) (1099511627776) := by simp only [q11EdgeS005G021082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14678284405 : Int) * (-14678284405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (215452033074066204025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082P06AtanDown * q11EdgeS005G021082P06AtanDown) = N3.frac (215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P06AtanDown ^ 2) = (q11EdgeS005G021082P06AtanDown * q11EdgeS005G021082P06AtanDown) := pow_two q11EdgeS005G021082P06AtanDown
  have hBridge10 : (q11EdgeS005G021082P06AtanDown ^ 2) = N3.frac (215452033074066204025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (464251144352835905025840562478128686935002258906005150197272379290801122844655957342753188054697265625 : Int) * (215452033074066204025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (100023852907780285029689137448765773633392614467624394740440735925162145158613529965368828701095895560125666160390869140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P06AtanP5 * (q11EdgeS005G021082P06AtanDown ^ 2)) = N3.frac (100023852907780285029689137448765773633392614467624394740440735925162145158613529965368828701095895560125666160390869140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (100023852907780285029689137448765773633392614467624394740440735925162145158613529965368828701095895560125666160390869140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (100023852907780285029689137448765773633392614467624394740440735925162145158613529965368828701095895560125666160390869140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P06AtanP5 * (q11EdgeS005G021082P06AtanDown ^ 2)) = q11EdgeS005G021082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P06AtanDown ^ 2) 5 q11EdgeS005G021082P06AtanP5 q11EdgeS005G021082P06AtanP6 q11EdgeS005G021082P06AtanP5_exact hBridge19
def q11EdgeS005G021082P06AtanSeries : QI := ⟨((-412785094068590600288320085546942143816225305411196437531841641312107976174407722333217184283983282343265744545529053502763873161833522610551676092877542867145 : Rat) / (9009 * 2 ^ 520)), ((-412785094040466767598521276638940808073647038173642214866056629803235578445519175719256053367682788720572304011922975252856890250159088767745797163431592640311 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS005G021082P06AtanShifted : QI := ⟨((9291584851607457001547226590532111251104964289324770088735202918979109713483475965062662384981171830399387432488545121714568659369383218876140820275977780795991011632715325859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((9291584851620867490019555391671971245613571314178961086055843093281386285208132025885083654486632204902274924875823487943054822578505571174798282836817755127316418522839326301 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G021082P06AtanPositive : QI := ⟨((9291584851607457001547226590532111251104964289324770088735202918979109713483475965062662384981171830399387432488545121714568659369383218876140820275977780795991011632715325859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((9291584851620867490019555391671971245613571314178961086055843093281386285208132025885083654486632204902274924875823487943054822578505571174798282836817755127316418522839326301 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G021082P06AtanValue : QI := ⟨((-692859539085 : Rat) / 1099511627776), ((-692859539083 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d94e9e34bb8866c7 : q11EdgeS005G021082P06AtanSeries.lo = N3.frac (-412785094068590600288320085546942143816225305411196437531841641312107976174407722333217184283983282343265744545529053502763873161833522610551676092877542867145) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_07b16ca69d21fa64 : q11EdgeS005G021082P06AtanSeries.hi = N3.frac (-412785094040466767598521276638940808073647038173642214866056629803235578445519175719256053367682788720572304011922975252856890250159088767745797163431592640311) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P06AtanSeries_exact : atser q11EdgeS005G021082P06AtanRatio = q11EdgeS005G021082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G021082P06AtanRatio q11EdgeS005G021082P06AtanDown q11EdgeS005G021082P06AtanUp q11EdgeS005G021082P06AtanH0 q11EdgeS005G021082P06AtanP6 q11EdgeS005G021082P06AtanSeries
    q11EdgeS005G021082P06AtanDown_exact q11EdgeS005G021082P06AtanUp_exact q11EdgeS005G021082P06AtanH0_exact q11EdgeS005G021082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P06AtanDown = N3.frac (-14678284405) (1099511627776) := by simp only [q11EdgeS005G021082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G021082P06AtanUp = N3.frac (-3669571101) (274877906944) := by simp only [q11EdgeS005G021082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G021082P06AtanH0 = N3.frac (1789392870045102855194375716834357397212105684842390110237810388989953402691753581273816870188511744693476430379117039440793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5c3eed6b159c0474
  have hBridge7 : q11EdgeS005G021082P06AtanP6 = N3.frac (100023852907780285029689137448765773633392614467624394740440735925162145158613529965368828701095895560125666160390869140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_492e1f35561e6273
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-14678284405 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G021082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-14678284405 : Int) * (1789392870045102855194375716834357397212105684842390110237810388989953402691753581273816870188511744693476430379117039440793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-26265217458801224886020578328120444151694841351033899638029883074058216732407051614114366200513941352293596593268861877693561812733165 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G021082P06AtanDown * q11EdgeS005G021082P06AtanH0) = N3.frac (-26265217458801224886020578328120444151694841351033899638029883074058216732407051614114366200513941352293596593268861877693561812733165) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G021082P06AtanDown) = N3.frac (14678284405) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-14678284405) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (14678284405 : Int) * (100023852907780285029689137448765773633392614467624394740440735925162145158613529965368828701095895560125666160390869140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1468178560264285260917741028212120141620787000182308530716175276957030762378023228312673468396412290209701305442301523211231689453125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G021082P06AtanDown) * q11EdgeS005G021082P06AtanP6) = N3.frac (1468178560264285260917741028212120141620787000182308530716175276957030762378023228312673468396412290209701305442301523211231689453125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1468178560264285260917741028212120141620787000182308530716175276957030762378023228312673468396412290209701305442301523211231689453125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1468178560264285260917741028212120141620787000182308530716175276957030762378023228312673468396412290209701305442301523211231689453125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G021082P06AtanDown) * q11EdgeS005G021082P06AtanP6) / (13 : Rat)) = N3.frac (1468178560264285260917741028212120141620787000182308530716175276957030762378023228312673468396412290209701305442301523211231689453125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-26265217458801224886020578328120444151694841351033899638029883074058216732407051614114366200513941352293596593268861877693561812733165 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1468178560264285260917741028212120141620787000182308530716175276957030762378023228312673468396412290209701305442301523211231689453125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-412785094068590600288320085546942143816225305411196437531841641312107976174407722333217184283983282343265744545529053502763873161833522610551676092877542867145 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G021082P06AtanDown * q11EdgeS005G021082P06AtanH0) - (((-q11EdgeS005G021082P06AtanDown) * q11EdgeS005G021082P06AtanP6) / (13 : Rat))) = N3.frac (-412785094068590600288320085546942143816225305411196437531841641312107976174407722333217184283983282343265744545529053502763873161833522610551676092877542867145) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-26265217458801224886020578328120444151694841351033899638029883074058216732407051614114366200513941352293596593268861877693561812733165 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1468178560264285260917741028212120141620787000182308530716175276957030762378023228312673468396412290209701305442301523211231689453125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-412785094068590600288318050651457617516853673422131335533325354901325723494784149714283321839346626403071303180101856075329642515824179580640505325755960835895 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G021082P06AtanDown * q11EdgeS005G021082P06AtanH0) + (((-q11EdgeS005G021082P06AtanDown) * q11EdgeS005G021082P06AtanP6) / (13 : Rat))) = N3.frac (-412785094068590600288318050651457617516853673422131335533325354901325723494784149714283321839346626403071303180101856075329642515824179580640505325755960835895) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-3669571101 : Int) * 1099511627776 - (-14678284405 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G021082P06AtanUp - q11EdgeS005G021082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-412785094068590600288318050651457617516853673422131335533325354901325723494784149714283321839346626403071303180101856075329642515824179580640505325755960835895 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-412785094040466767598521276638940808073647038173642214866056629803235578445519175719256053367682788720572304011922975252856890250159088767745797163431592640311 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G021082P06AtanDown * q11EdgeS005G021082P06AtanH0) + (((-q11EdgeS005G021082P06AtanDown) * q11EdgeS005G021082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G021082P06AtanUp - q11EdgeS005G021082P06AtanDown)) = N3.frac (-412785094040466767598521276638940808073647038173642214866056629803235578445519175719256053367682788720572304011922975252856890250159088767745797163431592640311) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G021082P06AtanSeries.lo = N3.frac (-412785094068590600288320085546942143816225305411196437531841641312107976174407722333217184283983282343265744545529053502763873161833522610551676092877542867145) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d94e9e34bb8866c7
  have hBridge53 : q11EdgeS005G021082P06AtanSeries.hi = N3.frac (-412785094040466767598521276638940808073647038173642214866056629803235578445519175719256053367682788720572304011922975252856890250159088767745797163431592640311) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07b16ca69d21fa64
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-412785094068590600288320085546942143816225305411196437531841641312107976174407722333217184283983282343265744545529053502763873161833522610551676092877542867145 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-412785094068590600288320085546942143816225305411196437531841641312107976174407722333217184283983282343265744545529053502763873161833522610551676092877542867145 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G021082P06AtanDown * q11EdgeS005G021082P06AtanH0) - (((-q11EdgeS005G021082P06AtanDown) * q11EdgeS005G021082P06AtanP6) / (13 : Rat))) = q11EdgeS005G021082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-412785094040466767598521276638940808073647038173642214866056629803235578445519175719256053367682788720572304011922975252856890250159088767745797163431592640311 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-412785094040466767598521276638940808073647038173642214866056629803235578445519175719256053367682788720572304011922975252856890250159088767745797163431592640311 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G021082P06AtanDown * q11EdgeS005G021082P06AtanH0) + (((-q11EdgeS005G021082P06AtanDown) * q11EdgeS005G021082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G021082P06AtanUp - q11EdgeS005G021082P06AtanDown)) = q11EdgeS005G021082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f5bc70143582c28c : q11EdgeS005G021082P06AtanShifted.lo = N3.frac (9291584851607457001547226590532111251104964289324770088735202918979109713483475965062662384981171830399387432488545121714568659369383218876140820275977780795991011632715325859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_825ee0874bb1524c : q11EdgeS005G021082P06AtanShifted.hi = N3.frac (9291584851620867490019555391671971245613571314178961086055843093281386285208132025885083654486632204902274924875823487943054822578505571174798282836817755127316418522839326301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P06AtanShifted_exact : atanS q11EdgeS005G021082P06AtanReduced = q11EdgeS005G021082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G021082P06AtanReduced q11EdgeS005G021082P06AtanRatio q11EdgeS005G021082P06AtanIndex q11EdgeS005G021082P06AtanSeries q11EdgeS005G021082P06AtanShifted
    q11EdgeS005G021082P06AtanIndex_exact q11EdgeS005G021082P06AtanRatio_exact q11EdgeS005G021082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G021082P06AtanSeries.lo = N3.frac (-412785094068590600288320085546942143816225305411196437531841641312107976174407722333217184283983282343265744545529053502763873161833522610551676092877542867145) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d94e9e34bb8866c7
  have hBridge9 : q11EdgeS005G021082P06AtanSeries.hi = N3.frac (-412785094040466767598521276638940808073647038173642214866056629803235578445519175719256053367682788720572304011922975252856890250159088767745797163431592640311) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07b16ca69d21fa64
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-412785094068590600288320085546942143816225305411196437531841641312107976174407722333217184283983282343265744545529053502763873161833522610551676092877542867145 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9291584851607457001547226590532111251104964289324770088735202918979109713483475965062662384981171830399387432488545121714568659369383218876140820275977780795991011632715325859 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G021082P06AtanSeries.lo) = N3.frac (9291584851607457001547226590532111251104964289324770088735202918979109713483475965062662384981171830399387432488545121714568659369383218876140820275977780795991011632715325859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-412785094040466767598521276638940808073647038173642214866056629803235578445519175719256053367682788720572304011922975252856890250159088767745797163431592640311 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9291584851620867490019555391671971245613571314178961086055843093281386285208132025885083654486632204902274924875823487943054822578505571174798282836817755127316418522839326301 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G021082P06AtanSeries.hi) = N3.frac (9291584851620867490019555391671971245613571314178961086055843093281386285208132025885083654486632204902274924875823487943054822578505571174798282836817755127316418522839326301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G021082P06AtanShifted.lo = N3.frac (9291584851607457001547226590532111251104964289324770088735202918979109713483475965062662384981171830399387432488545121714568659369383218876140820275977780795991011632715325859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5bc70143582c28c
  have hBridge21 : q11EdgeS005G021082P06AtanShifted.hi = N3.frac (9291584851620867490019555391671971245613571314178961086055843093281386285208132025885083654486632204902274924875823487943054822578505571174798282836817755127316418522839326301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_825ee0874bb1524c
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (9291584851607457001547226590532111251104964289324770088735202918979109713483475965062662384981171830399387432488545121714568659369383218876140820275977780795991011632715325859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9291584851607457001547226590532111251104964289324770088735202918979109713483475965062662384981171830399387432488545121714568659369383218876140820275977780795991011632715325859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G021082P06AtanSeries.lo) = q11EdgeS005G021082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (9291584851620867490019555391671971245613571314178961086055843093281386285208132025885083654486632204902274924875823487943054822578505571174798282836817755127316418522839326301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9291584851620867490019555391671971245613571314178961086055843093281386285208132025885083654486632204902274924875823487943054822578505571174798282836817755127316418522839326301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G021082P06AtanSeries.hi) = q11EdgeS005G021082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G021082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c3a0b6825ec0faac : q11EdgeS005G021082P06AtanPositive.lo = N3.frac (9291584851607457001547226590532111251104964289324770088735202918979109713483475965062662384981171830399387432488545121714568659369383218876140820275977780795991011632715325859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_abbb4c14d7ff7110 : q11EdgeS005G021082P06AtanPositive.hi = N3.frac (9291584851620867490019555391671971245613571314178961086055843093281386285208132025885083654486632204902274924875823487943054822578505571174798282836817755127316418522839326301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P06AtanPositive_exact : atanP q11EdgeS005G021082P06AtanMagnitude = q11EdgeS005G021082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G021082P06AtanMagnitude q11EdgeS005G021082P06AtanReduced q11EdgeS005G021082P06AtanShifted q11EdgeS005G021082P06AtanPositive
    q11EdgeS005G021082P06AtanReduced_exact q11EdgeS005G021082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P06AtanMagnitude = N3.frac (17110306514113327705839) (23459739352850000000000) := by simp only [q11EdgeS005G021082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (17110306514113327705839 : Int) * 1 ≤ (1 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G021082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082P06AtanShifted.lo = N3.frac (9291584851607457001547226590532111251104964289324770088735202918979109713483475965062662384981171830399387432488545121714568659369383218876140820275977780795991011632715325859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5bc70143582c28c
  have hBridge10 : q11EdgeS005G021082P06AtanShifted.hi = N3.frac (9291584851620867490019555391671971245613571314178961086055843093281386285208132025885083654486632204902274924875823487943054822578505571174798282836817755127316418522839326301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_825ee0874bb1524c
  have hBridge11 : q11EdgeS005G021082P06AtanPositive.lo = N3.frac (9291584851607457001547226590532111251104964289324770088735202918979109713483475965062662384981171830399387432488545121714568659369383218876140820275977780795991011632715325859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c3a0b6825ec0faac
  have hBridge12 : q11EdgeS005G021082P06AtanPositive.hi = N3.frac (9291584851620867490019555391671971245613571314178961086055843093281386285208132025885083654486632204902274924875823487943054822578505571174798282836817755127316418522839326301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_abbb4c14d7ff7110
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (9291584851607457001547226590532111251104964289324770088735202918979109713483475965062662384981171830399387432488545121714568659369383218876140820275977780795991011632715325859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9291584851607457001547226590532111251104964289324770088735202918979109713483475965062662384981171830399387432488545121714568659369383218876140820275977780795991011632715325859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G021082P06AtanShifted.lo = q11EdgeS005G021082P06AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (9291584851620867490019555391671971245613571314178961086055843093281386285208132025885083654486632204902274924875823487943054822578505571174798282836817755127316418522839326301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9291584851620867490019555391671971245613571314178961086055843093281386285208132025885083654486632204902274924875823487943054822578505571174798282836817755127316418522839326301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G021082P06AtanShifted.hi = q11EdgeS005G021082P06AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G021082P06AtanValue_exact : atanI q11EdgeS005G021082P06AtanArgument = q11EdgeS005G021082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G021082P06AtanArgument q11EdgeS005G021082P06AtanMagnitude q11EdgeS005G021082P06AtanPositive q11EdgeS005G021082P06AtanValue
    q11EdgeS005G021082P06AtanMagnitude_exact q11EdgeS005G021082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P06AtanArgument = N3.frac (-17110306514113327705839) (23459739352850000000000) := by simp only [q11EdgeS005G021082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-17110306514113327705839 : Int) * 1 < (0 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G021082P06AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082P06AtanPositive.lo = N3.frac (9291584851607457001547226590532111251104964289324770088735202918979109713483475965062662384981171830399387432488545121714568659369383218876140820275977780795991011632715325859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c3a0b6825ec0faac
  have hBridge10 : q11EdgeS005G021082P06AtanPositive.hi = N3.frac (9291584851620867490019555391671971245613571314178961086055843093281386285208132025885083654486632204902274924875823487943054822578505571174798282836817755127316418522839326301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_abbb4c14d7ff7110
  have hBridge11 : (-q11EdgeS005G021082P06AtanPositive.hi) = N3.frac (-9291584851620867490019555391671971245613571314178961086055843093281386285208132025885083654486632204902274924875823487943054822578505571174798282836817755127316418522839326301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (9291584851620867490019555391671971245613571314178961086055843093281386285208132025885083654486632204902274924875823487943054822578505571174798282836817755127316418522839326301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-692859539085 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-9291584851620867490019555391671971245613571314178961086055843093281386285208132025885083654486632204902274924875823487943054822578505571174798282836817755127316418522839326301 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5160632950619888879805105963476860004057700239475137762179777525081608518161663831342544512877646177335438408863440865453595103476340127624249265292898867342454905480281063424 rfl
  have hInt14 : (-9291584851620867490019555391671971245613571314178961086055843093281386285208132025885083654486632204902274924875823487943054822578505571174798282836817755127316418522839326301 : Int) * 1099511627776 < ((-692859539085 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9584355042648282173669307025883060377102163856925847582047708442507426167743192701129145618004389098550730659789153474407424028634600625384469087233445324657545094519718936575 rfl
  have hBridge15 : (rdn (-q11EdgeS005G021082P06AtanPositive.hi)) = N3.frac (-692859539085) 1099511627776 := root129_rdn_cert (-692859539085 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G021082P06AtanPositive.lo) = N3.frac (-9291584851607457001547226590532111251104964289324770088735202918979109713483475965062662384981171830399387432488545121714568659369383218876140820275977780795991011632715325859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (9291584851607457001547226590532111251104964289324770088735202918979109713483475965062662384981171830399387432488545121714568659369383218876140820275977780795991011632715325859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-692859539083 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-9291584851607457001547226590532111251104964289324770088735202918979109713483475965062662384981171830399387432488545121714568659369383218876140820275977780795991011632715325859 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5160632966833241501104759773017870762637868662696085067428769997017974940861278610423981271932004468376513986523533775947497439608401334334468523652209952648220609948644540415 rfl
  have hInt19 : (-9291584851607457001547226590532111251104964289324770088735202918979109713483475965062662384981171830399387432488545121714568659369383218876140820275977780795991011632715325859 : Int) * 1099511627776 ≤ (-692859539083 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9584355026434929552369653216342049618521995433704900276798715970571059745043577922047708858950030807509655082129060563913521692502539418674249828874134239351779390051355459584 rfl
  have hBridge20 : (rup (-q11EdgeS005G021082P06AtanPositive.lo)) = N3.frac (-692859539083) 1099511627776 := root129_rup_cert (-692859539083 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G021082P06AtanValue.lo = N3.frac (-692859539085) (1099511627776) := by simp only [q11EdgeS005G021082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G021082P06AtanValue.hi = N3.frac (-692859539083) (1099511627776) := by simp only [q11EdgeS005G021082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-692859539085 : Int) * 1099511627776 = (-692859539085 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G021082P06AtanPositive.hi)) = q11EdgeS005G021082P06AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-692859539083 : Int) * 1099511627776 = (-692859539083 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G021082P06AtanPositive.lo)) = q11EdgeS005G021082P06AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G021082P06 : EV := ⟨⟨((18204357477 : Rat) / 1099511627776), ((2275544685 : Rat) / 137438953472)⟩, ⟨((243777248003 : Rat) / 2199023255552), ((121888624003 : Rat) / 1099511627776)⟩, ⟨((-692859539085 : Rat) / 1099511627776), ((-692859539083 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G021082P06AtU_exact : edge q11EdgeS005G021082P06U q11EdgeS005G021082Y = q11EdgeS005G021082P06 := by
  refine q11Edge082_exact q11EdgeS005G021082P06U q11EdgeS005G021082Y q11EdgeS005G021082P06LogArgument q11EdgeS005G021082P06AtanArgument q11EdgeS005G021082P06LogValue q11EdgeS005G021082P06AtanValue q11EdgeS005G021082P06
    q11EdgeS005G021082P06LogArgument_exact q11EdgeS005G021082P06AtanArgument_exact q11EdgeS005G021082P06LogValue_exact q11EdgeS005G021082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P06U = N3.frac (-17110306514113327705839) (25989659636683470445000) := by simp only [q11EdgeS005G021082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-17110306514113327705839 : Int) * 1 < (0 : Int) * 25989659636683470445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G021082P06U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (5197931927336694089 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 5197931927336694089 ≤ (4691947870570000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G021082P06LogValue.lo = N3.frac (243777248003) (1099511627776) := by simp only [q11EdgeS005G021082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G021082P06LogValue.hi = N3.frac (121888624003) (549755813888) := by simp only [q11EdgeS005G021082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (243777248003 : Int) * (2199023255552 : Int) = (243777248003 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P06LogValue.lo) = N3.frac (243777248003) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (121888624003 : Int) * (1099511627776 : Int) = (121888624003 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P06LogValue.hi) = N3.frac (121888624003) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G021082P06AtanValue.lo = N3.frac (-692859539085) (1099511627776) := by simp only [q11EdgeS005G021082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G021082P06AtanValue.hi = N3.frac (-692859539083) (1099511627776) := by simp only [q11EdgeS005G021082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((121888624003 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-977623003773 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P06LogValue.hi) - (1 : Rat)) = N3.frac (-977623003773) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (28575932972474047351054737080320000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-17110306514113327705839 : Int) * (-977623003773 : Int) * (28575932972474047351054737080320000 : Int) = (16727429249804200249515026131130547 : Int) * 25989659636683470445000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P06LogValue.hi) - (1 : Rat))) = N3.frac (16727429249804200249515026131130547) (28575932972474047351054737080320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (4691947870570000000 : Int) * (-692859539085 : Int) * (44649895269490698986023026688 : Int) = (-25397350304796698720534765625 : Int) * 5197931927336694089 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G021082Y * q11EdgeS005G021082P06AtanValue.lo) = N3.frac (-25397350304796698720534765625) (44649895269490698986023026688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (28575932972474047351054737080320000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (28575932972474047351054737080320000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((16727429249804200249515026131130547 : Int) * 44649895269490698986023026688 + (-25397350304796698720534765625 : Int) * 28575932972474047351054737080320000) * (28575932972474047351054737080320000 : Int) = (473125054734313068372776131130547 : Int) * 28575932972474047351054737080320000 * 44649895269490698986023026688 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P06AtanValue.lo)) = N3.frac (473125054734313068372776131130547) (28575932972474047351054737080320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((243777248003 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1955246007549 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1955246007549) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (57151865944948094702109474160640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-17110306514113327705839 : Int) * (-1955246007549 : Int) * (57151865944948094702109474160640000 : Int) = (33454858499659731418572392245378611 : Int) * 25989659636683470445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P06LogValue.lo) - (1 : Rat))) = N3.frac (33454858499659731418572392245378611) (57151865944948094702109474160640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (4691947870570000000 : Int) * (-692859539083 : Int) * (44649895269490698986023026688 : Int) = (-25397350304723387035057109375 : Int) * 5197931927336694089 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G021082Y * q11EdgeS005G021082P06AtanValue.hi) = N3.frac (-25397350304723387035057109375) (44649895269490698986023026688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (57151865944948094702109474160640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (57151865944948094702109474160640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((33454858499659731418572392245378611 : Int) * 44649895269490698986023026688 + (-25397350304723387035057109375 : Int) * 57151865944948094702109474160640000) * (57151865944948094702109474160640000 : Int) = (946250109613796013699292245378611 : Int) * 57151865944948094702109474160640000 * 44649895269490698986023026688 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P06AtanValue.hi)) = N3.frac (946250109613796013699292245378611) (57151865944948094702109474160640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (28575932972474047351054737080320000 : Nat) := by decide +kernel
  have hInt79 : (18204357477 : Int) * 28575932972474047351054737080320000 ≤ (473125054734313068372776131130547 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (473125054734313068372776131130547 : Int) * 1099511627776 < ((18204357477 : Int)+1) * 28575932972474047351054737080320000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P06AtanValue.lo))) = N3.frac (18204357477) 1099511627776 := root129_rdn_cert (18204357477 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (57151865944948094702109474160640000 : Nat) := by decide +kernel
  have hInt83 : ((18204357480 : Int)-1) * 57151865944948094702109474160640000 < (946250109613796013699292245378611 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (946250109613796013699292245378611 : Int) * 1099511627776 ≤ (18204357480 : Int) * 57151865944948094702109474160640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P06AtanValue.hi))) = N3.frac (18204357480) 1099511627776 := root129_rup_cert (18204357480 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G021082P06.g.lo = N3.frac (18204357477) (1099511627776) := by simp only [q11EdgeS005G021082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (18204357477 : Int) * 1099511627776 = (18204357477 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P06AtanValue.lo))) = q11EdgeS005G021082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G021082P06.g.hi = N3.frac (2275544685) (137438953472) := by simp only [q11EdgeS005G021082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (18204357480 : Int) * 137438953472 = (2275544685 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P06AtanValue.hi))) = q11EdgeS005G021082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G021082P06.l.lo = N3.frac (243777248003) (2199023255552) := by simp only [q11EdgeS005G021082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (243777248003 : Int) * 2199023255552 = (243777248003 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P06LogValue.lo) = q11EdgeS005G021082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G021082P06.l.hi = N3.frac (121888624003) (1099511627776) := by simp only [q11EdgeS005G021082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (121888624003 : Int) * 1099511627776 = (121888624003 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P06LogValue.hi) = q11EdgeS005G021082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G021082P06.a.lo = N3.frac (-692859539085) (1099511627776) := by simp only [q11EdgeS005G021082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-692859539085 : Int) * 1099511627776 = (-692859539085 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G021082P06AtanValue.lo = q11EdgeS005G021082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G021082P06.a.hi = N3.frac (-692859539083) (1099511627776) := by simp only [q11EdgeS005G021082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-692859539083 : Int) * 1099511627776 = (-692859539083 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G021082P06AtanValue.hi = q11EdgeS005G021082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G021082P06_exact : edge (q11EdgeS005G021082X - pinnedEdge 6) q11EdgeS005G021082Y = q11EdgeS005G021082P06 := by
  rw [q11EdgeS005G021082P06U_exact]
  exact q11EdgeS005G021082P06AtU_exact

end Li2Lean.P0.Q11Data
end
