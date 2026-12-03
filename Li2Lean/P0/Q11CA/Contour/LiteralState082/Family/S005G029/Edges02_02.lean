/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G029.Coordinates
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

def q11EdgeS005G029082P02U : Rat := ((-931646885938669739 : Rat) / 1924364635402445000)
def q11EdgeS005G029082P02LogArgument : Rat := ((2047471930643465930709826908914328121 : Rat) / 3703179249987585076227111978025000000)
def q11EdgeS005G029082P02AtanArgument : Rat := ((-931646885938669739 : Rat) / 1086050648250000000)
theorem q11EdgeS005G029082P02U_exact : q11EdgeS005G029082X - pinnedEdge 2 = q11EdgeS005G029082P02U := by
  have hBridge1 : q11EdgeS005G029082X = N3.frac (30535431762552761) (1924364635402445000) := by simp only [q11EdgeS005G029082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((30535431762552761 : Int) * 32 - (16 : Int) * 1924364635402445000) * (1924364635402445000 : Int) = (-931646885938669739 : Int) * 1924364635402445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G029082X - pinnedEdge 2) = N3.frac (-931646885938669739) (1924364635402445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G029082P02U = N3.frac (-931646885938669739) (1924364635402445000) := by simp only [q11EdgeS005G029082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-931646885938669739 : Int) * 1924364635402445000 = (-931646885938669739 : Int) * 1924364635402445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G029082X - pinnedEdge 2) = q11EdgeS005G029082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G029082P02LogArgument_exact : q11EdgeS005G029082P02U ^ 2 + q11EdgeS005G029082Y ^ 2 = q11EdgeS005G029082P02LogArgument := by
  have hBridge1 : q11EdgeS005G029082P02U = N3.frac (-931646885938669739) (1924364635402445000) := by simp only [q11EdgeS005G029082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-931646885938669739 : Int) * (-931646885938669739 : Int) * (3703179249987585076227111978025000000 : Int) = (867965920079220702647326908914328121 : Int) * 1924364635402445000 * 1924364635402445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P02U * q11EdgeS005G029082P02U) = N3.frac (867965920079220702647326908914328121) (3703179249987585076227111978025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P02U ^ 2) = (q11EdgeS005G029082P02U * q11EdgeS005G029082P02U) := pow_two q11EdgeS005G029082P02U
  have hBridge8 : (q11EdgeS005G029082P02U ^ 2) = N3.frac (867965920079220702647326908914328121) (3703179249987585076227111978025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082Y = N3.frac (217210129650000) (384872927080489) := by simp only [q11EdgeS005G029082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (148127169999503403049084479121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (217210129650000 : Int) * (217210129650000 : Int) * (148127169999503403049084479121 : Int) = (47180240422569809122500000000 : Int) * 384872927080489 * 384872927080489 := by decide +kernel
  have hBridge14 : (q11EdgeS005G029082Y * q11EdgeS005G029082Y) = N3.frac (47180240422569809122500000000) (148127169999503403049084479121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G029082Y ^ 2) = (q11EdgeS005G029082Y * q11EdgeS005G029082Y) := pow_two q11EdgeS005G029082Y
  have hBridge16 : (q11EdgeS005G029082Y ^ 2) = N3.frac (47180240422569809122500000000) (148127169999503403049084479121) := hBridge15.trans hBridge14
  have hInt17 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (148127169999503403049084479121 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((867965920079220702647326908914328121 : Int) * 148127169999503403049084479121 + (47180240422569809122500000000 : Int) * 3703179249987585076227111978025000000) * (3703179249987585076227111978025000000 : Int) = (2047471930643465930709826908914328121 : Int) * 3703179249987585076227111978025000000 * 148127169999503403049084479121 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G029082P02U ^ 2) + (q11EdgeS005G029082Y ^ 2)) = N3.frac (2047471930643465930709826908914328121) (3703179249987585076227111978025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G029082P02LogArgument = N3.frac (2047471930643465930709826908914328121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2047471930643465930709826908914328121 : Int) * 3703179249987585076227111978025000000 = (2047471930643465930709826908914328121 : Int) * 3703179249987585076227111978025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G029082P02U ^ 2) + (q11EdgeS005G029082Y ^ 2)) = q11EdgeS005G029082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G029082P02AtanArgument_exact : q11EdgeS005G029082P02U / q11EdgeS005G029082Y = q11EdgeS005G029082P02AtanArgument := by
  have hBridge1 : q11EdgeS005G029082P02U = N3.frac (-931646885938669739) (1924364635402445000) := by simp only [q11EdgeS005G029082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082Y = N3.frac (217210129650000) (384872927080489) := by simp only [q11EdgeS005G029082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (217210129650000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-931646885938669739 : Int) * 384872927080489 * (1086050648250000000 : Int) = (-931646885938669739 : Int) * 1924364635402445000 * (217210129650000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P02U / q11EdgeS005G029082Y) = N3.frac (-931646885938669739) (1086050648250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G029082P02AtanArgument = N3.frac (-931646885938669739) (1086050648250000000) := by simp only [q11EdgeS005G029082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-931646885938669739 : Int) * 1086050648250000000 = (-931646885938669739 : Int) * 1086050648250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G029082P02U / q11EdgeS005G029082Y) = q11EdgeS005G029082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G029082P02LogK : Int := -1
def q11EdgeS005G029082P02LogDown : Rat := ((1215830530101 : Rat) / 1099511627776)
def q11EdgeS005G029082P02LogUp : Rat := ((607915265051 : Rat) / 549755813888)
def q11EdgeS005G029082P02LogY : Rat := ((116318902325 : Rat) / 2315342157877)
theorem q11EdgeS005G029082P02LogK_exact : logRed q11EdgeS005G029082P02LogArgument = q11EdgeS005G029082P02LogK := by
  have hBridge1 : q11EdgeS005G029082P02LogArgument = N3.frac (2047471930643465930709826908914328121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3703179249987585076227111978025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-601758088484031728177891425613761719 : Int) * 2047471930643465930709826908914328121 + (332709467199799363699710265774566331 : Int) * 3703179249987585076227111978025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G029082P02LogArgument.num = (2047471930643465930709826908914328121 : Int) ∧ q11EdgeS005G029082P02LogArgument.den = (3703179249987585076227111978025000000 : Nat) := N3.canonical hInt2 (-601758088484031728177891425613761719) (332709467199799363699710265774566331) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 120 ≤ 2047471930643465930709826908914328121 := by decide +kernel
  have hInt6 : (2047471930643465930709826908914328121 : Nat) < 2 ^ (120 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 2047471930643465930709826908914328121 = 120 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 121 ≤ 3703179249987585076227111978025000000 := by decide +kernel
  have hInt9 : (3703179249987585076227111978025000000 : Nat) < 2 ^ (121 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 3703179249987585076227111978025000000 = 121 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1851589624993792538113555989012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2047471930643465930709826908914328121 : Int) * 2 * (1851589624993792538113555989012500000 : Int) = (2047471930643465930709826908914328121 : Int) * 3703179249987585076227111978025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G029082P02LogArgument / pow2z (-1 : Int)) = N3.frac (2047471930643465930709826908914328121) (1851589624993792538113555989012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (1851589624993792538113555989012500000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (2047471930643465930709826908914328121 : Int) * 3 ≤ (4 : Int) * 1851589624993792538113555989012500000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G029082P02LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (1851589624993792538113555989012500000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 1851589624993792538113555989012500000 ≤ (2047471930643465930709826908914328121 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G029082P02LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (120 : Int) - 121 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G029082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G029082P02LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2047471930643465930709826908914328121 : Int) - (Nat.log2 3703179249987585076227111978025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G029082P02LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS005G029082P02LogDown_exact : rdn (q11EdgeS005G029082P02LogArgument / pow2z q11EdgeS005G029082P02LogK) = q11EdgeS005G029082P02LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G029082P02LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G029082P02LogK]
  have hBridge9 : pow2z q11EdgeS005G029082P02LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G029082P02LogArgument = N3.frac (2047471930643465930709826908914328121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1851589624993792538113555989012500000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2047471930643465930709826908914328121 : Int) * 2 * (1851589624993792538113555989012500000 : Int) = (2047471930643465930709826908914328121 : Int) * 3703179249987585076227111978025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G029082P02LogArgument / pow2z q11EdgeS005G029082P02LogK) = N3.frac (2047471930643465930709826908914328121) (1851589624993792538113555989012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (1851589624993792538113555989012500000 : Nat) := by decide +kernel
  have hInt18 : (1215830530101 : Int) * 1851589624993792538113555989012500000 ≤ (2047471930643465930709826908914328121 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (2047471930643465930709826908914328121 : Int) * 1099511627776 < ((1215830530101 : Int)+1) * 1851589624993792538113555989012500000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G029082P02LogArgument / pow2z q11EdgeS005G029082P02LogK)) = N3.frac (1215830530101) 1099511627776 := root129_rdn_cert (1215830530101 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G029082P02LogDown = N3.frac (1215830530101) (1099511627776) := by simp only [q11EdgeS005G029082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1215830530101 : Int) * 1099511627776 = (1215830530101 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G029082P02LogArgument / pow2z q11EdgeS005G029082P02LogK)) = q11EdgeS005G029082P02LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G029082P02LogUp_exact : rup (q11EdgeS005G029082P02LogArgument / pow2z q11EdgeS005G029082P02LogK) = q11EdgeS005G029082P02LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G029082P02LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G029082P02LogK]
  have hBridge16 : pow2z q11EdgeS005G029082P02LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G029082P02LogArgument = N3.frac (2047471930643465930709826908914328121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1851589624993792538113555989012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2047471930643465930709826908914328121 : Int) * 2 * (1851589624993792538113555989012500000 : Int) = (2047471930643465930709826908914328121 : Int) * 3703179249987585076227111978025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G029082P02LogArgument / pow2z q11EdgeS005G029082P02LogK) = N3.frac (2047471930643465930709826908914328121) (1851589624993792538113555989012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (1851589624993792538113555989012500000 : Nat) := by decide +kernel
  have hInt25 : ((1215830530102 : Int)-1) * 1851589624993792538113555989012500000 < (2047471930643465930709826908914328121 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (2047471930643465930709826908914328121 : Int) * 1099511627776 ≤ (1215830530102 : Int) * 1851589624993792538113555989012500000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G029082P02LogArgument / pow2z q11EdgeS005G029082P02LogK)) = N3.frac (1215830530102) 1099511627776 := root129_rup_cert (1215830530102 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G029082P02LogUp = N3.frac (607915265051) (549755813888) := by simp only [q11EdgeS005G029082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1215830530102 : Int) * 549755813888 = (607915265051 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G029082P02LogArgument / pow2z q11EdgeS005G029082P02LogK)) = q11EdgeS005G029082P02LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G029082P02LogY_exact : logCoordinate q11EdgeS005G029082P02LogDown = q11EdgeS005G029082P02LogY := by
  have hBridge1 : q11EdgeS005G029082P02LogDown = N3.frac (1215830530101) (1099511627776) := by simp only [q11EdgeS005G029082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1215830530101 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (116318902325 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G029082P02LogDown - (1 : Rat)) = N3.frac (116318902325) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1215830530101 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2315342157877 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G029082P02LogDown + (1 : Rat)) = N3.frac (2315342157877) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2315342157877 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2315342157877 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (116318902325 : Int) * 1099511627776 * (2315342157877 : Int) = (116318902325 : Int) * 1099511627776 * (2315342157877 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G029082P02LogDown - (1 : Rat)) / (q11EdgeS005G029082P02LogDown + (1 : Rat))) = N3.frac (116318902325) (2315342157877) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G029082P02LogDown = ((q11EdgeS005G029082P02LogDown - (1 : Rat)) / (q11EdgeS005G029082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G029082P02LogDown = N3.frac (116318902325) (2315342157877) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G029082P02LogY = N3.frac (116318902325) (2315342157877) := by simp only [q11EdgeS005G029082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2315342157877 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2315342157877 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (116318902325 : Int) * 2315342157877 = (116318902325 : Int) * 2315342157877 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G029082P02LogDown = q11EdgeS005G029082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G029082P02LogH0 : Rat := ((438684975120767149187861079949730632354108202485012863423828465211611919301029015635999841818896576157781842229700979362063876 : Rat) / 438315662353532978933663805345283109620550625171737518158244459445137554855159306634622454502607231718559118143048278343078251)
def q11EdgeS005G029082P02LogH1 : Rat := ((27295668253603938752532945768379046825831399083786360945895608956633050749988898501492377246841319073 : Rat) / 81762964725485100075032550919662803775409423675910595566432000570490428482003166680045848660953433219)
def q11EdgeS005G029082P02LogH2 : Rat := ((15279531582402398121515170126610254351711208601203967350626416097707047794336 : Rat) / 76259907811699896430986183653266810165317804253894826387255644289771599706055)
def q11EdgeS005G029082P02LogH3 : Rat := ((407240840134345505069879067685464446526833234304137 : Rat) / 2845089367282339851426625986427759254583379853321459)
def q11EdgeS005G029082P02LogH4 : Rat := ((59090673171810586738269044 : Rat) / 530720121496209756521565771)
def q11EdgeS005G029082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G029082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G029082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G029082P02LogP1 : Rat := ((13530087038092890405625 : Rat) / 5360809308042522793147129)
def q11EdgeS005G029082P02LogP2 : Rat := ((183063255258369243990211378204957177031640625 : Rat) / 28738276437195352034612383701290497521044240942641)
def q11EdgeS005G029082P02LogP3 : Rat := ((2476861777122351869165801200381282136751820892746942781115478515625 : Rat) / 154060419821615952385830674047003656899631927785646113913647766241962827689)
def q11EdgeS005G029082P02LogP4 : Rat := ((33512155425790854660229232304544414300168284486193442099582820180841775358032379150390625 : Rat) / 825888532580657576515480312319826300761711350261723187539717177479701297798011784646927764252054881)
def q11EdgeS005G029082P02LogP5 : Rat := ((453422379745047171248179187188211363362260231320513063363851924085137320510501530693954405250382328033447265625 : Rat) / 4427430932863969484178422276214980905258087122946843617760045044900379341971306127622449035379871027460193112556043215586649)
def q11EdgeS005G029082P02LogP6 : Rat := ((6134844262969695065177525717498596436072621010933510038833094383654656000879893416057477762699541893508572523226714193820953369140625 : Rat) / 23734612955612557438343019828343195437705585138578855831223194868674659182923085161667130673229451201583598073461720293631595718741595531256705080721)
theorem q11EdgeS005G029082P02LogH6_exact : hsum (q11EdgeS005G029082P02LogY ^ 2) 6 0 = q11EdgeS005G029082P02LogH6 := by
  have hBridge1 : q11EdgeS005G029082P02LogY = N3.frac (116318902325) (2315342157877) := by simp only [q11EdgeS005G029082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2315342157877 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2315342157877 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5360809308042522793147129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (116318902325 : Int) * (116318902325 : Int) * (5360809308042522793147129 : Int) = (13530087038092890405625 : Int) * 2315342157877 * 2315342157877 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogY) = N3.frac (13530087038092890405625) (5360809308042522793147129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P02LogY ^ 2) = (q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogY) := pow_two q11EdgeS005G029082P02LogY
  have hBridge8 : (q11EdgeS005G029082P02LogY ^ 2) = N3.frac (13530087038092890405625) (5360809308042522793147129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G029082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G029082P02LogH5_exact : hsum (q11EdgeS005G029082P02LogY ^ 2) 5 1 = q11EdgeS005G029082P02LogH5 := by
  have hBridge1 : q11EdgeS005G029082P02LogY = N3.frac (116318902325) (2315342157877) := by simp only [q11EdgeS005G029082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2315342157877 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2315342157877 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5360809308042522793147129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (116318902325 : Int) * (116318902325 : Int) * (5360809308042522793147129 : Int) = (13530087038092890405625 : Int) * 2315342157877 * 2315342157877 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogY) = N3.frac (13530087038092890405625) (5360809308042522793147129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P02LogY ^ 2) = (q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogY) := pow_two q11EdgeS005G029082P02LogY
  have hBridge8 : (q11EdgeS005G029082P02LogY ^ 2) = N3.frac (13530087038092890405625) (5360809308042522793147129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5360809308042522793147129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13530087038092890405625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5360809308042522793147129 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P02LogY ^ 2) * q11EdgeS005G029082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G029082P02LogY ^ 2) * q11EdgeS005G029082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G029082P02LogY ^ 2) * q11EdgeS005G029082P02LogH6)) = q11EdgeS005G029082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P02LogY ^ 2) 5 0 q11EdgeS005G029082P02LogH6 q11EdgeS005G029082P02LogH5 q11EdgeS005G029082P02LogH6_exact hBridge32
theorem q11EdgeS005G029082P02LogH4_exact : hsum (q11EdgeS005G029082P02LogY ^ 2) 4 2 = q11EdgeS005G029082P02LogH4 := by
  have hBridge1 : q11EdgeS005G029082P02LogY = N3.frac (116318902325) (2315342157877) := by simp only [q11EdgeS005G029082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2315342157877 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2315342157877 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5360809308042522793147129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (116318902325 : Int) * (116318902325 : Int) * (5360809308042522793147129 : Int) = (13530087038092890405625 : Int) * 2315342157877 * 2315342157877 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogY) = N3.frac (13530087038092890405625) (5360809308042522793147129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P02LogY ^ 2) = (q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogY) := pow_two q11EdgeS005G029082P02LogY
  have hBridge8 : (q11EdgeS005G029082P02LogY ^ 2) = N3.frac (13530087038092890405625) (5360809308042522793147129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P02LogH4 = N3.frac (59090673171810586738269044) (530720121496209756521565771) := by simp only [q11EdgeS005G029082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5360809308042522793147129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (58968902388467750724618419 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13530087038092890405625 : Int) * (1 : Int) * (58968902388467750724618419 : Int) = (13530087038092890405625 : Int) * 5360809308042522793147129 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P02LogY ^ 2) * q11EdgeS005G029082P02LogH5) = N3.frac (13530087038092890405625) (58968902388467750724618419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (58968902388467750724618419 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (530720121496209756521565771 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 58968902388467750724618419 + (13530087038092890405625 : Int) * 9) * (530720121496209756521565771 : Int) = (59090673171810586738269044 : Int) * 9 * 58968902388467750724618419 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G029082P02LogY ^ 2) * q11EdgeS005G029082P02LogH5)) = N3.frac (59090673171810586738269044) (530720121496209756521565771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (530720121496209756521565771 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (530720121496209756521565771 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (59090673171810586738269044 : Int) * 530720121496209756521565771 = (59090673171810586738269044 : Int) * 530720121496209756521565771 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G029082P02LogY ^ 2) * q11EdgeS005G029082P02LogH5)) = q11EdgeS005G029082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P02LogY ^ 2) 4 1 q11EdgeS005G029082P02LogH5 q11EdgeS005G029082P02LogH4 q11EdgeS005G029082P02LogH5_exact hBridge32
theorem q11EdgeS005G029082P02LogH3_exact : hsum (q11EdgeS005G029082P02LogY ^ 2) 3 3 = q11EdgeS005G029082P02LogH3 := by
  have hBridge1 : q11EdgeS005G029082P02LogY = N3.frac (116318902325) (2315342157877) := by simp only [q11EdgeS005G029082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2315342157877 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2315342157877 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5360809308042522793147129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (116318902325 : Int) * (116318902325 : Int) * (5360809308042522793147129 : Int) = (13530087038092890405625 : Int) * 2315342157877 * 2315342157877 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogY) = N3.frac (13530087038092890405625) (5360809308042522793147129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P02LogY ^ 2) = (q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogY) := pow_two q11EdgeS005G029082P02LogY
  have hBridge8 : (q11EdgeS005G029082P02LogY ^ 2) = N3.frac (13530087038092890405625) (5360809308042522793147129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P02LogH3 = N3.frac (407240840134345505069879067685464446526833234304137) (2845089367282339851426625986427759254583379853321459) := by simp only [q11EdgeS005G029082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P02LogH4 = N3.frac (59090673171810586738269044) (530720121496209756521565771) := by simp only [q11EdgeS005G029082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5360809308042522793147129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (530720121496209756521565771 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2845089367282339851426625986427759254583379853321459 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13530087038092890405625 : Int) * (59090673171810586738269044 : Int) * (2845089367282339851426625986427759254583379853321459 : Int) = (799501951154097723218212481498838729207540972500 : Int) * 5360809308042522793147129 * 530720121496209756521565771 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P02LogY ^ 2) * q11EdgeS005G029082P02LogH4) = N3.frac (799501951154097723218212481498838729207540972500) (2845089367282339851426625986427759254583379853321459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2845089367282339851426625986427759254583379853321459 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2845089367282339851426625986427759254583379853321459 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2845089367282339851426625986427759254583379853321459 + (799501951154097723218212481498838729207540972500 : Int) * 7) * (2845089367282339851426625986427759254583379853321459 : Int) = (407240840134345505069879067685464446526833234304137 : Int) * 7 * 2845089367282339851426625986427759254583379853321459 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G029082P02LogY ^ 2) * q11EdgeS005G029082P02LogH4)) = N3.frac (407240840134345505069879067685464446526833234304137) (2845089367282339851426625986427759254583379853321459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2845089367282339851426625986427759254583379853321459 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2845089367282339851426625986427759254583379853321459 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (407240840134345505069879067685464446526833234304137 : Int) * 2845089367282339851426625986427759254583379853321459 = (407240840134345505069879067685464446526833234304137 : Int) * 2845089367282339851426625986427759254583379853321459 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G029082P02LogY ^ 2) * q11EdgeS005G029082P02LogH4)) = q11EdgeS005G029082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P02LogY ^ 2) 3 2 q11EdgeS005G029082P02LogH4 q11EdgeS005G029082P02LogH3 q11EdgeS005G029082P02LogH4_exact hBridge32
theorem q11EdgeS005G029082P02LogH2_exact : hsum (q11EdgeS005G029082P02LogY ^ 2) 2 4 = q11EdgeS005G029082P02LogH2 := by
  have hBridge1 : q11EdgeS005G029082P02LogY = N3.frac (116318902325) (2315342157877) := by simp only [q11EdgeS005G029082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2315342157877 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2315342157877 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5360809308042522793147129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (116318902325 : Int) * (116318902325 : Int) * (5360809308042522793147129 : Int) = (13530087038092890405625 : Int) * 2315342157877 * 2315342157877 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogY) = N3.frac (13530087038092890405625) (5360809308042522793147129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P02LogY ^ 2) = (q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogY) := pow_two q11EdgeS005G029082P02LogY
  have hBridge8 : (q11EdgeS005G029082P02LogY ^ 2) = N3.frac (13530087038092890405625) (5360809308042522793147129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P02LogH2 = N3.frac (15279531582402398121515170126610254351711208601203967350626416097707047794336) (76259907811699896430986183653266810165317804253894826387255644289771599706055) := by simp only [q11EdgeS005G029082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P02LogH3 = N3.frac (407240840134345505069879067685464446526833234304137) (2845089367282339851426625986427759254583379853321459) := by simp only [q11EdgeS005G029082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5360809308042522793147129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2845089367282339851426625986427759254583379853321459 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15251981562339979286197236730653362033063560850778965277451128857954319941211 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13530087038092890405625 : Int) * (407240840134345505069879067685464446526833234304137 : Int) * (15251981562339979286197236730653362033063560850778965277451128857954319941211 : Int) = (5510004012483767063586679191378463729529550085000414635057447950545570625 : Int) * 5360809308042522793147129 * 2845089367282339851426625986427759254583379853321459 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P02LogY ^ 2) * q11EdgeS005G029082P02LogH3) = N3.frac (5510004012483767063586679191378463729529550085000414635057447950545570625) (15251981562339979286197236730653362033063560850778965277451128857954319941211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15251981562339979286197236730653362033063560850778965277451128857954319941211 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (76259907811699896430986183653266810165317804253894826387255644289771599706055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15251981562339979286197236730653362033063560850778965277451128857954319941211 + (5510004012483767063586679191378463729529550085000414635057447950545570625 : Int) * 5) * (76259907811699896430986183653266810165317804253894826387255644289771599706055 : Int) = (15279531582402398121515170126610254351711208601203967350626416097707047794336 : Int) * 5 * 15251981562339979286197236730653362033063560850778965277451128857954319941211 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G029082P02LogY ^ 2) * q11EdgeS005G029082P02LogH3)) = N3.frac (15279531582402398121515170126610254351711208601203967350626416097707047794336) (76259907811699896430986183653266810165317804253894826387255644289771599706055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (76259907811699896430986183653266810165317804253894826387255644289771599706055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (76259907811699896430986183653266810165317804253894826387255644289771599706055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15279531582402398121515170126610254351711208601203967350626416097707047794336 : Int) * 76259907811699896430986183653266810165317804253894826387255644289771599706055 = (15279531582402398121515170126610254351711208601203967350626416097707047794336 : Int) * 76259907811699896430986183653266810165317804253894826387255644289771599706055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G029082P02LogY ^ 2) * q11EdgeS005G029082P02LogH3)) = q11EdgeS005G029082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P02LogY ^ 2) 2 3 q11EdgeS005G029082P02LogH3 q11EdgeS005G029082P02LogH2 q11EdgeS005G029082P02LogH3_exact hBridge32
theorem q11EdgeS005G029082P02LogH1_exact : hsum (q11EdgeS005G029082P02LogY ^ 2) 1 5 = q11EdgeS005G029082P02LogH1 := by
  have hBridge1 : q11EdgeS005G029082P02LogY = N3.frac (116318902325) (2315342157877) := by simp only [q11EdgeS005G029082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2315342157877 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2315342157877 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5360809308042522793147129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (116318902325 : Int) * (116318902325 : Int) * (5360809308042522793147129 : Int) = (13530087038092890405625 : Int) * 2315342157877 * 2315342157877 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogY) = N3.frac (13530087038092890405625) (5360809308042522793147129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P02LogY ^ 2) = (q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogY) := pow_two q11EdgeS005G029082P02LogY
  have hBridge8 : (q11EdgeS005G029082P02LogY ^ 2) = N3.frac (13530087038092890405625) (5360809308042522793147129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P02LogH1 = N3.frac (27295668253603938752532945768379046825831399083786360945895608956633050749988898501492377246841319073) (81762964725485100075032550919662803775409423675910595566432000570490428482003166680045848660953433219) := by simp only [q11EdgeS005G029082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P02LogH2 = N3.frac (15279531582402398121515170126610254351711208601203967350626416097707047794336) (76259907811699896430986183653266810165317804253894826387255644289771599706055) := by simp only [q11EdgeS005G029082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5360809308042522793147129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (76259907811699896430986183653266810165317804253894826387255644289771599706055 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (81762964725485100075032550919662803775409423675910595566432000570490428482003166680045848660953433219 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13530087038092890405625 : Int) * (15279531582402398121515170126610254351711208601203967350626416097707047794336 : Int) * (81762964725485100075032550919662803775409423675910595566432000570490428482003166680045848660953433219 : Int) = (41346678442238727522095461824778900694924525149495757084942099802907922654509608143761026523508000 : Int) * 5360809308042522793147129 * 76259907811699896430986183653266810165317804253894826387255644289771599706055 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P02LogY ^ 2) * q11EdgeS005G029082P02LogH2) = N3.frac (41346678442238727522095461824778900694924525149495757084942099802907922654509608143761026523508000) (81762964725485100075032550919662803775409423675910595566432000570490428482003166680045848660953433219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (81762964725485100075032550919662803775409423675910595566432000570490428482003166680045848660953433219 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (81762964725485100075032550919662803775409423675910595566432000570490428482003166680045848660953433219 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 81762964725485100075032550919662803775409423675910595566432000570490428482003166680045848660953433219 + (41346678442238727522095461824778900694924525149495757084942099802907922654509608143761026523508000 : Int) * 3) * (81762964725485100075032550919662803775409423675910595566432000570490428482003166680045848660953433219 : Int) = (27295668253603938752532945768379046825831399083786360945895608956633050749988898501492377246841319073 : Int) * 3 * 81762964725485100075032550919662803775409423675910595566432000570490428482003166680045848660953433219 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G029082P02LogY ^ 2) * q11EdgeS005G029082P02LogH2)) = N3.frac (27295668253603938752532945768379046825831399083786360945895608956633050749988898501492377246841319073) (81762964725485100075032550919662803775409423675910595566432000570490428482003166680045848660953433219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (81762964725485100075032550919662803775409423675910595566432000570490428482003166680045848660953433219 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (81762964725485100075032550919662803775409423675910595566432000570490428482003166680045848660953433219 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (27295668253603938752532945768379046825831399083786360945895608956633050749988898501492377246841319073 : Int) * 81762964725485100075032550919662803775409423675910595566432000570490428482003166680045848660953433219 = (27295668253603938752532945768379046825831399083786360945895608956633050749988898501492377246841319073 : Int) * 81762964725485100075032550919662803775409423675910595566432000570490428482003166680045848660953433219 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G029082P02LogY ^ 2) * q11EdgeS005G029082P02LogH2)) = q11EdgeS005G029082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P02LogY ^ 2) 1 4 q11EdgeS005G029082P02LogH2 q11EdgeS005G029082P02LogH1 q11EdgeS005G029082P02LogH2_exact hBridge32
theorem q11EdgeS005G029082P02LogH0_exact : hsum (q11EdgeS005G029082P02LogY ^ 2) 0 6 = q11EdgeS005G029082P02LogH0 := by
  have hBridge1 : q11EdgeS005G029082P02LogY = N3.frac (116318902325) (2315342157877) := by simp only [q11EdgeS005G029082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2315342157877 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2315342157877 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5360809308042522793147129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (116318902325 : Int) * (116318902325 : Int) * (5360809308042522793147129 : Int) = (13530087038092890405625 : Int) * 2315342157877 * 2315342157877 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogY) = N3.frac (13530087038092890405625) (5360809308042522793147129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P02LogY ^ 2) = (q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogY) := pow_two q11EdgeS005G029082P02LogY
  have hBridge8 : (q11EdgeS005G029082P02LogY ^ 2) = N3.frac (13530087038092890405625) (5360809308042522793147129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P02LogH0 = N3.frac (438684975120767149187861079949730632354108202485012863423828465211611919301029015635999841818896576157781842229700979362063876) (438315662353532978933663805345283109620550625171737518158244459445137554855159306634622454502607231718559118143048278343078251) := by simp only [q11EdgeS005G029082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P02LogH1 = N3.frac (27295668253603938752532945768379046825831399083786360945895608956633050749988898501492377246841319073) (81762964725485100075032550919662803775409423675910595566432000570490428482003166680045848660953433219) := by simp only [q11EdgeS005G029082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5360809308042522793147129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (81762964725485100075032550919662803775409423675910595566432000570490428482003166680045848660953433219 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (438315662353532978933663805345283109620550625171737518158244459445137554855159306634622454502607231718559118143048278343078251 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13530087038092890405625 : Int) * (27295668253603938752532945768379046825831399083786360945895608956633050749988898501492377246841319073 : Int) * (438315662353532978933663805345283109620550625171737518158244459445137554855159306634622454502607231718559118143048278343078251 : Int) = (369312767234170254197274604447522733557577313275345265584005766474364445869709001377387316289344439222724086652701018985625 : Int) * 5360809308042522793147129 * 81762964725485100075032550919662803775409423675910595566432000570490428482003166680045848660953433219 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P02LogY ^ 2) * q11EdgeS005G029082P02LogH1) = N3.frac (369312767234170254197274604447522733557577313275345265584005766474364445869709001377387316289344439222724086652701018985625) (438315662353532978933663805345283109620550625171737518158244459445137554855159306634622454502607231718559118143048278343078251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (438315662353532978933663805345283109620550625171737518158244459445137554855159306634622454502607231718559118143048278343078251 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (438315662353532978933663805345283109620550625171737518158244459445137554855159306634622454502607231718559118143048278343078251 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 438315662353532978933663805345283109620550625171737518158244459445137554855159306634622454502607231718559118143048278343078251 + (369312767234170254197274604447522733557577313275345265584005766474364445869709001377387316289344439222724086652701018985625 : Int) * 1) * (438315662353532978933663805345283109620550625171737518158244459445137554855159306634622454502607231718559118143048278343078251 : Int) = (438684975120767149187861079949730632354108202485012863423828465211611919301029015635999841818896576157781842229700979362063876 : Int) * 1 * 438315662353532978933663805345283109620550625171737518158244459445137554855159306634622454502607231718559118143048278343078251 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G029082P02LogY ^ 2) * q11EdgeS005G029082P02LogH1)) = N3.frac (438684975120767149187861079949730632354108202485012863423828465211611919301029015635999841818896576157781842229700979362063876) (438315662353532978933663805345283109620550625171737518158244459445137554855159306634622454502607231718559118143048278343078251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (438315662353532978933663805345283109620550625171737518158244459445137554855159306634622454502607231718559118143048278343078251 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (438315662353532978933663805345283109620550625171737518158244459445137554855159306634622454502607231718559118143048278343078251 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (438684975120767149187861079949730632354108202485012863423828465211611919301029015635999841818896576157781842229700979362063876 : Int) * 438315662353532978933663805345283109620550625171737518158244459445137554855159306634622454502607231718559118143048278343078251 = (438684975120767149187861079949730632354108202485012863423828465211611919301029015635999841818896576157781842229700979362063876 : Int) * 438315662353532978933663805345283109620550625171737518158244459445137554855159306634622454502607231718559118143048278343078251 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G029082P02LogY ^ 2) * q11EdgeS005G029082P02LogH1)) = q11EdgeS005G029082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P02LogY ^ 2) 0 5 q11EdgeS005G029082P02LogH1 q11EdgeS005G029082P02LogH0 q11EdgeS005G029082P02LogH1_exact hBridge32
theorem q11EdgeS005G029082P02LogP0_exact : (q11EdgeS005G029082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G029082P02LogP0 := by
  have hBridge1 : q11EdgeS005G029082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G029082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G029082P02LogP1_exact : (q11EdgeS005G029082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G029082P02LogP1 := by
  have hBridge1 : q11EdgeS005G029082P02LogP1 = N3.frac (13530087038092890405625) (5360809308042522793147129) := by simp only [q11EdgeS005G029082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P02LogY = N3.frac (116318902325) (2315342157877) := by simp only [q11EdgeS005G029082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2315342157877 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2315342157877 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5360809308042522793147129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (116318902325 : Int) * (116318902325 : Int) * (5360809308042522793147129 : Int) = (13530087038092890405625 : Int) * 2315342157877 * 2315342157877 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogY) = N3.frac (13530087038092890405625) (5360809308042522793147129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P02LogY ^ 2) = (q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogY) := pow_two q11EdgeS005G029082P02LogY
  have hBridge10 : (q11EdgeS005G029082P02LogY ^ 2) = N3.frac (13530087038092890405625) (5360809308042522793147129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5360809308042522793147129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5360809308042522793147129 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (13530087038092890405625 : Int) * (5360809308042522793147129 : Int) = (13530087038092890405625 : Int) * 1 * 5360809308042522793147129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P02LogP0 * (q11EdgeS005G029082P02LogY ^ 2)) = N3.frac (13530087038092890405625) (5360809308042522793147129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5360809308042522793147129 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5360809308042522793147129 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13530087038092890405625 : Int) * 5360809308042522793147129 = (13530087038092890405625 : Int) * 5360809308042522793147129 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P02LogP0 * (q11EdgeS005G029082P02LogY ^ 2)) = q11EdgeS005G029082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P02LogY ^ 2) 0 q11EdgeS005G029082P02LogP0 q11EdgeS005G029082P02LogP1 q11EdgeS005G029082P02LogP0_exact hBridge19
theorem q11EdgeS005G029082P02LogP2_exact : (q11EdgeS005G029082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G029082P02LogP2 := by
  have hBridge1 : q11EdgeS005G029082P02LogP2 = N3.frac (183063255258369243990211378204957177031640625) (28738276437195352034612383701290497521044240942641) := by simp only [q11EdgeS005G029082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P02LogP1 = N3.frac (13530087038092890405625) (5360809308042522793147129) := by simp only [q11EdgeS005G029082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P02LogY = N3.frac (116318902325) (2315342157877) := by simp only [q11EdgeS005G029082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2315342157877 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2315342157877 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5360809308042522793147129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (116318902325 : Int) * (116318902325 : Int) * (5360809308042522793147129 : Int) = (13530087038092890405625 : Int) * 2315342157877 * 2315342157877 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogY) = N3.frac (13530087038092890405625) (5360809308042522793147129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P02LogY ^ 2) = (q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogY) := pow_two q11EdgeS005G029082P02LogY
  have hBridge10 : (q11EdgeS005G029082P02LogY ^ 2) = N3.frac (13530087038092890405625) (5360809308042522793147129) := hBridge9.trans hBridge8
  have hInt11 : (5360809308042522793147129 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5360809308042522793147129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (28738276437195352034612383701290497521044240942641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13530087038092890405625 : Int) * (13530087038092890405625 : Int) * (28738276437195352034612383701290497521044240942641 : Int) = (183063255258369243990211378204957177031640625 : Int) * 5360809308042522793147129 * 5360809308042522793147129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P02LogP1 * (q11EdgeS005G029082P02LogY ^ 2)) = N3.frac (183063255258369243990211378204957177031640625) (28738276437195352034612383701290497521044240942641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (28738276437195352034612383701290497521044240942641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (28738276437195352034612383701290497521044240942641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (183063255258369243990211378204957177031640625 : Int) * 28738276437195352034612383701290497521044240942641 = (183063255258369243990211378204957177031640625 : Int) * 28738276437195352034612383701290497521044240942641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P02LogP1 * (q11EdgeS005G029082P02LogY ^ 2)) = q11EdgeS005G029082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P02LogY ^ 2) 1 q11EdgeS005G029082P02LogP1 q11EdgeS005G029082P02LogP2 q11EdgeS005G029082P02LogP1_exact hBridge19
theorem q11EdgeS005G029082P02LogP3_exact : (q11EdgeS005G029082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G029082P02LogP3 := by
  have hBridge1 : q11EdgeS005G029082P02LogP3 = N3.frac (2476861777122351869165801200381282136751820892746942781115478515625) (154060419821615952385830674047003656899631927785646113913647766241962827689) := by simp only [q11EdgeS005G029082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P02LogP2 = N3.frac (183063255258369243990211378204957177031640625) (28738276437195352034612383701290497521044240942641) := by simp only [q11EdgeS005G029082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P02LogY = N3.frac (116318902325) (2315342157877) := by simp only [q11EdgeS005G029082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2315342157877 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2315342157877 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5360809308042522793147129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (116318902325 : Int) * (116318902325 : Int) * (5360809308042522793147129 : Int) = (13530087038092890405625 : Int) * 2315342157877 * 2315342157877 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogY) = N3.frac (13530087038092890405625) (5360809308042522793147129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P02LogY ^ 2) = (q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogY) := pow_two q11EdgeS005G029082P02LogY
  have hBridge10 : (q11EdgeS005G029082P02LogY ^ 2) = N3.frac (13530087038092890405625) (5360809308042522793147129) := hBridge9.trans hBridge8
  have hInt11 : (28738276437195352034612383701290497521044240942641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5360809308042522793147129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (154060419821615952385830674047003656899631927785646113913647766241962827689 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (183063255258369243990211378204957177031640625 : Int) * (13530087038092890405625 : Int) * (154060419821615952385830674047003656899631927785646113913647766241962827689 : Int) = (2476861777122351869165801200381282136751820892746942781115478515625 : Int) * 28738276437195352034612383701290497521044240942641 * 5360809308042522793147129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P02LogP2 * (q11EdgeS005G029082P02LogY ^ 2)) = N3.frac (2476861777122351869165801200381282136751820892746942781115478515625) (154060419821615952385830674047003656899631927785646113913647766241962827689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (154060419821615952385830674047003656899631927785646113913647766241962827689 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (154060419821615952385830674047003656899631927785646113913647766241962827689 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2476861777122351869165801200381282136751820892746942781115478515625 : Int) * 154060419821615952385830674047003656899631927785646113913647766241962827689 = (2476861777122351869165801200381282136751820892746942781115478515625 : Int) * 154060419821615952385830674047003656899631927785646113913647766241962827689 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P02LogP2 * (q11EdgeS005G029082P02LogY ^ 2)) = q11EdgeS005G029082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P02LogY ^ 2) 2 q11EdgeS005G029082P02LogP2 q11EdgeS005G029082P02LogP3 q11EdgeS005G029082P02LogP2_exact hBridge19
theorem q11EdgeS005G029082P02LogP4_exact : (q11EdgeS005G029082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G029082P02LogP4 := by
  have hBridge1 : q11EdgeS005G029082P02LogP4 = N3.frac (33512155425790854660229232304544414300168284486193442099582820180841775358032379150390625) (825888532580657576515480312319826300761711350261723187539717177479701297798011784646927764252054881) := by simp only [q11EdgeS005G029082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P02LogP3 = N3.frac (2476861777122351869165801200381282136751820892746942781115478515625) (154060419821615952385830674047003656899631927785646113913647766241962827689) := by simp only [q11EdgeS005G029082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P02LogY = N3.frac (116318902325) (2315342157877) := by simp only [q11EdgeS005G029082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2315342157877 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2315342157877 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5360809308042522793147129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (116318902325 : Int) * (116318902325 : Int) * (5360809308042522793147129 : Int) = (13530087038092890405625 : Int) * 2315342157877 * 2315342157877 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogY) = N3.frac (13530087038092890405625) (5360809308042522793147129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P02LogY ^ 2) = (q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogY) := pow_two q11EdgeS005G029082P02LogY
  have hBridge10 : (q11EdgeS005G029082P02LogY ^ 2) = N3.frac (13530087038092890405625) (5360809308042522793147129) := hBridge9.trans hBridge8
  have hInt11 : (154060419821615952385830674047003656899631927785646113913647766241962827689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5360809308042522793147129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (825888532580657576515480312319826300761711350261723187539717177479701297798011784646927764252054881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2476861777122351869165801200381282136751820892746942781115478515625 : Int) * (13530087038092890405625 : Int) * (825888532580657576515480312319826300761711350261723187539717177479701297798011784646927764252054881 : Int) = (33512155425790854660229232304544414300168284486193442099582820180841775358032379150390625 : Int) * 154060419821615952385830674047003656899631927785646113913647766241962827689 * 5360809308042522793147129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P02LogP3 * (q11EdgeS005G029082P02LogY ^ 2)) = N3.frac (33512155425790854660229232304544414300168284486193442099582820180841775358032379150390625) (825888532580657576515480312319826300761711350261723187539717177479701297798011784646927764252054881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (825888532580657576515480312319826300761711350261723187539717177479701297798011784646927764252054881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (825888532580657576515480312319826300761711350261723187539717177479701297798011784646927764252054881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (33512155425790854660229232304544414300168284486193442099582820180841775358032379150390625 : Int) * 825888532580657576515480312319826300761711350261723187539717177479701297798011784646927764252054881 = (33512155425790854660229232304544414300168284486193442099582820180841775358032379150390625 : Int) * 825888532580657576515480312319826300761711350261723187539717177479701297798011784646927764252054881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P02LogP3 * (q11EdgeS005G029082P02LogY ^ 2)) = q11EdgeS005G029082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P02LogY ^ 2) 3 q11EdgeS005G029082P02LogP3 q11EdgeS005G029082P02LogP4 q11EdgeS005G029082P02LogP3_exact hBridge19
theorem q11EdgeS005G029082P02LogP5_exact : (q11EdgeS005G029082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G029082P02LogP5 := by
  have hBridge1 : q11EdgeS005G029082P02LogP5 = N3.frac (453422379745047171248179187188211363362260231320513063363851924085137320510501530693954405250382328033447265625) (4427430932863969484178422276214980905258087122946843617760045044900379341971306127622449035379871027460193112556043215586649) := by simp only [q11EdgeS005G029082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P02LogP4 = N3.frac (33512155425790854660229232304544414300168284486193442099582820180841775358032379150390625) (825888532580657576515480312319826300761711350261723187539717177479701297798011784646927764252054881) := by simp only [q11EdgeS005G029082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P02LogY = N3.frac (116318902325) (2315342157877) := by simp only [q11EdgeS005G029082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2315342157877 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2315342157877 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5360809308042522793147129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (116318902325 : Int) * (116318902325 : Int) * (5360809308042522793147129 : Int) = (13530087038092890405625 : Int) * 2315342157877 * 2315342157877 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogY) = N3.frac (13530087038092890405625) (5360809308042522793147129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P02LogY ^ 2) = (q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogY) := pow_two q11EdgeS005G029082P02LogY
  have hBridge10 : (q11EdgeS005G029082P02LogY ^ 2) = N3.frac (13530087038092890405625) (5360809308042522793147129) := hBridge9.trans hBridge8
  have hInt11 : (825888532580657576515480312319826300761711350261723187539717177479701297798011784646927764252054881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5360809308042522793147129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4427430932863969484178422276214980905258087122946843617760045044900379341971306127622449035379871027460193112556043215586649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (33512155425790854660229232304544414300168284486193442099582820180841775358032379150390625 : Int) * (13530087038092890405625 : Int) * (4427430932863969484178422276214980905258087122946843617760045044900379341971306127622449035379871027460193112556043215586649 : Int) = (453422379745047171248179187188211363362260231320513063363851924085137320510501530693954405250382328033447265625 : Int) * 825888532580657576515480312319826300761711350261723187539717177479701297798011784646927764252054881 * 5360809308042522793147129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P02LogP4 * (q11EdgeS005G029082P02LogY ^ 2)) = N3.frac (453422379745047171248179187188211363362260231320513063363851924085137320510501530693954405250382328033447265625) (4427430932863969484178422276214980905258087122946843617760045044900379341971306127622449035379871027460193112556043215586649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4427430932863969484178422276214980905258087122946843617760045044900379341971306127622449035379871027460193112556043215586649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4427430932863969484178422276214980905258087122946843617760045044900379341971306127622449035379871027460193112556043215586649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (453422379745047171248179187188211363362260231320513063363851924085137320510501530693954405250382328033447265625 : Int) * 4427430932863969484178422276214980905258087122946843617760045044900379341971306127622449035379871027460193112556043215586649 = (453422379745047171248179187188211363362260231320513063363851924085137320510501530693954405250382328033447265625 : Int) * 4427430932863969484178422276214980905258087122946843617760045044900379341971306127622449035379871027460193112556043215586649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P02LogP4 * (q11EdgeS005G029082P02LogY ^ 2)) = q11EdgeS005G029082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P02LogY ^ 2) 4 q11EdgeS005G029082P02LogP4 q11EdgeS005G029082P02LogP5 q11EdgeS005G029082P02LogP4_exact hBridge19
theorem q11EdgeS005G029082P02LogP6_exact : (q11EdgeS005G029082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G029082P02LogP6 := by
  have hBridge1 : q11EdgeS005G029082P02LogP6 = N3.frac (6134844262969695065177525717498596436072621010933510038833094383654656000879893416057477762699541893508572523226714193820953369140625) (23734612955612557438343019828343195437705585138578855831223194868674659182923085161667130673229451201583598073461720293631595718741595531256705080721) := by simp only [q11EdgeS005G029082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P02LogP5 = N3.frac (453422379745047171248179187188211363362260231320513063363851924085137320510501530693954405250382328033447265625) (4427430932863969484178422276214980905258087122946843617760045044900379341971306127622449035379871027460193112556043215586649) := by simp only [q11EdgeS005G029082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P02LogY = N3.frac (116318902325) (2315342157877) := by simp only [q11EdgeS005G029082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2315342157877 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2315342157877 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5360809308042522793147129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (116318902325 : Int) * (116318902325 : Int) * (5360809308042522793147129 : Int) = (13530087038092890405625 : Int) * 2315342157877 * 2315342157877 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogY) = N3.frac (13530087038092890405625) (5360809308042522793147129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P02LogY ^ 2) = (q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogY) := pow_two q11EdgeS005G029082P02LogY
  have hBridge10 : (q11EdgeS005G029082P02LogY ^ 2) = N3.frac (13530087038092890405625) (5360809308042522793147129) := hBridge9.trans hBridge8
  have hInt11 : (4427430932863969484178422276214980905258087122946843617760045044900379341971306127622449035379871027460193112556043215586649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5360809308042522793147129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (23734612955612557438343019828343195437705585138578855831223194868674659182923085161667130673229451201583598073461720293631595718741595531256705080721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (453422379745047171248179187188211363362260231320513063363851924085137320510501530693954405250382328033447265625 : Int) * (13530087038092890405625 : Int) * (23734612955612557438343019828343195437705585138578855831223194868674659182923085161667130673229451201583598073461720293631595718741595531256705080721 : Int) = (6134844262969695065177525717498596436072621010933510038833094383654656000879893416057477762699541893508572523226714193820953369140625 : Int) * 4427430932863969484178422276214980905258087122946843617760045044900379341971306127622449035379871027460193112556043215586649 * 5360809308042522793147129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P02LogP5 * (q11EdgeS005G029082P02LogY ^ 2)) = N3.frac (6134844262969695065177525717498596436072621010933510038833094383654656000879893416057477762699541893508572523226714193820953369140625) (23734612955612557438343019828343195437705585138578855831223194868674659182923085161667130673229451201583598073461720293631595718741595531256705080721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23734612955612557438343019828343195437705585138578855831223194868674659182923085161667130673229451201583598073461720293631595718741595531256705080721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (23734612955612557438343019828343195437705585138578855831223194868674659182923085161667130673229451201583598073461720293631595718741595531256705080721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6134844262969695065177525717498596436072621010933510038833094383654656000879893416057477762699541893508572523226714193820953369140625 : Int) * 23734612955612557438343019828343195437705585138578855831223194868674659182923085161667130673229451201583598073461720293631595718741595531256705080721 = (6134844262969695065177525717498596436072621010933510038833094383654656000879893416057477762699541893508572523226714193820953369140625 : Int) * 23734612955612557438343019828343195437705585138578855831223194868674659182923085161667130673229451201583598073461720293631595718741595531256705080721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P02LogP5 * (q11EdgeS005G029082P02LogY ^ 2)) = q11EdgeS005G029082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P02LogY ^ 2) 5 q11EdgeS005G029082P02LogP5 q11EdgeS005G029082P02LogP6 q11EdgeS005G029082P02LogP5_exact hBridge19
def q11EdgeS005G029082P02LogPositive : QI := ⟨((-162888766349 : Rat) / 274877906944), ((-651555065395 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G029082P02LogPositive_exact : logPos q11EdgeS005G029082P02LogArgument q11EdgeS005G029082P02LogK = q11EdgeS005G029082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G029082P02LogArgument q11EdgeS005G029082P02LogK q11EdgeS005G029082P02LogDown q11EdgeS005G029082P02LogUp q11EdgeS005G029082P02LogY q11EdgeS005G029082P02LogH0 q11EdgeS005G029082P02LogP6 q11EdgeS005G029082P02LogPositive
    q11EdgeS005G029082P02LogDown_exact q11EdgeS005G029082P02LogUp_exact q11EdgeS005G029082P02LogY_exact q11EdgeS005G029082P02LogH0_exact q11EdgeS005G029082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P02LogDown = N3.frac (1215830530101) (1099511627776) := by simp only [q11EdgeS005G029082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G029082P02LogUp = N3.frac (607915265051) (549755813888) := by simp only [q11EdgeS005G029082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G029082P02LogY = N3.frac (116318902325) (2315342157877) := by simp only [q11EdgeS005G029082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G029082P02LogH0 = N3.frac (438684975120767149187861079949730632354108202485012863423828465211611919301029015635999841818896576157781842229700979362063876) (438315662353532978933663805345283109620550625171737518158244459445137554855159306634622454502607231718559118143048278343078251) := by simp only [q11EdgeS005G029082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G029082P02LogP6 = N3.frac (6134844262969695065177525717498596436072621010933510038833094383654656000879893416057477762699541893508572523226714193820953369140625) (23734612955612557438343019828343195437705585138578855831223194868674659182923085161667130673229451201583598073461720293631595718741595531256705080721) := by simp only [q11EdgeS005G029082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1215830530101 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G029082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2315342157877 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2315342157877 ≤ (116318902325 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G029082P02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2315342157877 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (438315662353532978933663805345283109620550625171737518158244459445137554855159306634622454502607231718559118143048278343078251 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1014850731504915579898953137505799082092326423150052139005950197489784200353436007210005876607264882609834027750519581945452523797007033127 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (116318902325 : Int) * (438684975120767149187861079949730632354108202485012863423828465211611919301029015635999841818896576157781842229700979362063876 : Int) * (1014850731504915579898953137505799082092326423150052139005950197489784200353436007210005876607264882609834027750519581945452523797007033127 : Int) = (51027354772517569105451516034341733334857996817335533536964868322504147296982176341754763354247681181373949894975148432372748802854911700 : Int) * 2315342157877 * 438315662353532978933663805345283109620550625171737518158244459445137554855159306634622454502607231718559118143048278343078251 := by decide +kernel
  have hBridge21 : (q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogH0) = N3.frac (51027354772517569105451516034341733334857996817335533536964868322504147296982176341754763354247681181373949894975148432372748802854911700) (1014850731504915579898953137505799082092326423150052139005950197489784200353436007210005876607264882609834027750519581945452523797007033127) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1014850731504915579898953137505799082092326423150052139005950197489784200353436007210005876607264882609834027750519581945452523797007033127 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1014850731504915579898953137505799082092326423150052139005950197489784200353436007210005876607264882609834027750519581945452523797007033127 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (51027354772517569105451516034341733334857996817335533536964868322504147296982176341754763354247681181373949894975148432372748802854911700 : Int) * (1014850731504915579898953137505799082092326423150052139005950197489784200353436007210005876607264882609834027750519581945452523797007033127 : Int) = (102054709545035138210903032068683466669715993634671067073929736645008294593964352683509526708495362362747899789950296864745497605709823400 : Int) * 1 * 1014850731504915579898953137505799082092326423150052139005950197489784200353436007210005876607264882609834027750519581945452523797007033127 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogH0)) = N3.frac (102054709545035138210903032068683466669715993634671067073929736645008294593964352683509526708495362362747899789950296864745497605709823400) (1014850731504915579898953137505799082092326423150052139005950197489784200353436007210005876607264882609834027750519581945452523797007033127) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2315342157877 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (23734612955612557438343019828343195437705585138578855831223194868674659182923085161667130673229451201583598073461720293631595718741595531256705080721 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (54953749977023379557651734908676732250466791024572110141389996519651259023656669666732613735738013301423038483018719432013580892298040568297839743221549610989317 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (116318902325 : Int) * (6134844262969695065177525717498596436072621010933510038833094383654656000879893416057477762699541893508572523226714193820953369140625 : Int) * (54953749977023379557651734908676732250466791024572110141389996519651259023656669666732613735738013301423038483018719432013580892298040568297839743221549610989317 : Int) = (713598350603458574721419122718894782172124309977517711276433662589832007897823436318800342465307541833269198879386962141750593483448028564453125 : Int) * 2315342157877 * 23734612955612557438343019828343195437705585138578855831223194868674659182923085161667130673229451201583598073461720293631595718741595531256705080721 := by decide +kernel
  have hBridge31 : (q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogP6) = N3.frac (713598350603458574721419122718894782172124309977517711276433662589832007897823436318800342465307541833269198879386962141750593483448028564453125) (54953749977023379557651734908676732250466791024572110141389996519651259023656669666732613735738013301423038483018719432013580892298040568297839743221549610989317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2315342157877 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2315342157877 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5360809308042522793147129 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (116318902325 : Int) * (116318902325 : Int) * (5360809308042522793147129 : Int) = (13530087038092890405625 : Int) * 2315342157877 * 2315342157877 := by decide +kernel
  have hBridge36 : (q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogY) = N3.frac (13530087038092890405625) (5360809308042522793147129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G029082P02LogY ^ 2) = (q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogY) := pow_two q11EdgeS005G029082P02LogY
  have hBridge38 : (q11EdgeS005G029082P02LogY ^ 2) = N3.frac (13530087038092890405625) (5360809308042522793147129) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5360809308042522793147129 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5360809308042522793147129 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5360809308042522793147129 - (13530087038092890405625 : Int) * 1) * (5360809308042522793147129 : Int) = (5347279221004429902741504 : Int) * 1 * 5360809308042522793147129 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G029082P02LogY ^ 2)) = N3.frac (5347279221004429902741504) (5360809308042522793147129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (54953749977023379557651734908676732250466791024572110141389996519651259023656669666732613735738013301423038483018719432013580892298040568297839743221549610989317 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5360809308042522793147129 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (54815052818155361917076246032207693465982897451494809813610856169092044569669269722782319574181851686521335558534213545297449384363276023715353447703426935816192 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5347279221004429902741504 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (713598350603458574721419122718894782172124309977517711276433662589832007897823436318800342465307541833269198879386962141750593483448028564453125 : Int) * 5360809308042522793147129 * (54815052818155361917076246032207693465982897451494809813610856169092044569669269722782319574181851686521335558534213545297449384363276023715353447703426935816192 : Int) = (713598350603458574721419122718894782172124309977517711276433662589832007897823436318800342465307541833269198879386962141750593483448028564453125 : Int) * 54953749977023379557651734908676732250466791024572110141389996519651259023656669666732613735738013301423038483018719432013580892298040568297839743221549610989317 * (5347279221004429902741504 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogP6) / ((1 : Rat) - (q11EdgeS005G029082P02LogY ^ 2))) = N3.frac (713598350603458574721419122718894782172124309977517711276433662589832007897823436318800342465307541833269198879386962141750593483448028564453125) (54815052818155361917076246032207693465982897451494809813610856169092044569669269722782319574181851686521335558534213545297449384363276023715353447703426935816192) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (54815052818155361917076246032207693465982897451494809813610856169092044569669269722782319574181851686521335558534213545297449384363276023715353447703426935816192 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (27407526409077680958538123016103846732991448725747404906805428084546022284834634861391159787090925843260667779267106772648724692181638011857676723851713467908096 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (713598350603458574721419122718894782172124309977517711276433662589832007897823436318800342465307541833269198879386962141750593483448028564453125 : Int) * (27407526409077680958538123016103846732991448725747404906805428084546022284834634861391159787090925843260667779267106772648724692181638011857676723851713467908096 : Int) = (713598350603458574721419122718894782172124309977517711276433662589832007897823436318800342465307541833269198879386962141750593483448028564453125 : Int) * 1 * 54815052818155361917076246032207693465982897451494809813610856169092044569669269722782319574181851686521335558534213545297449384363276023715353447703426935816192 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogP6) / ((1 : Rat) - (q11EdgeS005G029082P02LogY ^ 2)))) = N3.frac (713598350603458574721419122718894782172124309977517711276433662589832007897823436318800342465307541833269198879386962141750593483448028564453125) (27407526409077680958538123016103846732991448725747404906805428084546022284834634861391159787090925843260667779267106772648724692181638011857676723851713467908096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge60 : (q11EdgeS005G029082P02LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G029082P02LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge61 : (q11EdgeS005G029082P02LogK : Rat) = N3.frac (-1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G029082P02LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((607915265051 : Int) * 1099511627776 - (1215830530101 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G029082P02LogUp - q11EdgeS005G029082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1215830530101 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1215830530101 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1215830530101 : Int) = (1 : Int) * 1099511627776 * (1215830530101 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G029082P02LogUp - q11EdgeS005G029082P02LogDown) / q11EdgeS005G029082P02LogDown) = N3.frac (1) (1215830530101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1014850731504915579898953137505799082092326423150052139005950197489784200353436007210005876607264882609834027750519581945452523797007033127 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (27407526409077680958538123016103846732991448725747404906805428084546022284834634861391159787090925843260667779267106772648724692181638011857676723851713467908096 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (82222579227233042875614369048311540198974346177242214720416284253638066854503904584173479361272777529782003337801320317946174076544914035573030171555140403724288 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((102054709545035138210903032068683466669715993634671067073929736645008294593964352683509526708495362362747899789950296864745497605709823400 : Int) * 27407526409077680958538123016103846732991448725747404906805428084546022284834634861391159787090925843260667779267106772648724692181638011857676723851713467908096 - (713598350603458574721419122718894782172124309977517711276433662589832007897823436318800342465307541833269198879386962141750593483448028564453125 : Int) * 1014850731504915579898953137505799082092326423150052139005950197489784200353436007210005876607264882609834027750519581945452523797007033127) * (82222579227233042875614369048311540198974346177242214720416284253638066854503904584173479361272777529782003337801320317946174076544914035573030171555140403724288 : Int) = (8268409511451647112350733714201249124177828353186396447618237587890974920134809292544956668232207754641478272613269861826302844962544246841103580182028908010225 : Int) * 1014850731504915579898953137505799082092326423150052139005950197489784200353436007210005876607264882609834027750519581945452523797007033127 * 27407526409077680958538123016103846732991448725747404906805428084546022284834634861391159787090925843260667779267106772648724692181638011857676723851713467908096 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogP6) / ((1 : Rat) - (q11EdgeS005G029082P02LogY ^ 2))))) = N3.frac (8268409511451647112350733714201249124177828353186396447618237587890974920134809292544956668232207754641478272613269861826302844962544246841103580182028908010225) (82222579227233042875614369048311540198974346177242214720416284253638066854503904584173479361272777529782003337801320317946174076544914035573030171555140403724288) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G029082P02LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (82222579227233042875614369048311540198974346177242214720416284253638066854503904584173479361272777529782003337801320317946174076544914035573030171555140403724288 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (39206781018845101774031815075069208240019963348981006012161390425509484698535873691641559296261204495326043766880664977048003233215767877375140271928377344000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((8268409511451647112350733714201249124177828353186396447618237587890974920134809292544956668232207754641478272613269861826302844962544246841103580182028908010225 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 82222579227233042875614369048311540198974346177242214720416284253638066854503904584173479361272777529782003337801320317946174076544914035573030171555140403724288) * (39206781018845101774031815075069208240019963348981006012161390425509484698535873691641559296261204495326043766880664977048003233215767877375140271928377344000000000000000000000 : Int) = (-23233384827743369734878293268248904747868311957877950868250339346004365210001588347431431780384248126808073890661413329080514998066409893903252731947652967301664085540614072667 : Int) * 82222579227233042875614369048311540198974346177242214720416284253638066854503904584173479361272777529782003337801320317946174076544914035573030171555140403724288 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogP6) / ((1 : Rat) - (q11EdgeS005G029082P02LogY ^ 2))))) + ((q11EdgeS005G029082P02LogK : Rat) * L2.hi)) = N3.frac (-23233384827743369734878293268248904747868311957877950868250339346004365210001588347431431780384248126808073890661413329080514998066409893903252731947652967301664085540614072667) (39206781018845101774031815075069208240019963348981006012161390425509484698535873691641559296261204495326043766880664977048003233215767877375140271928377344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1014850731504915579898953137505799082092326423150052139005950197489784200353436007210005876607264882609834027750519581945452523797007033127 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (27407526409077680958538123016103846732991448725747404906805428084546022284834634861391159787090925843260667779267106772648724692181638011857676723851713467908096 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (82222579227233042875614369048311540198974346177242214720416284253638066854503904584173479361272777529782003337801320317946174076544914035573030171555140403724288 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((102054709545035138210903032068683466669715993634671067073929736645008294593964352683509526708495362362747899789950296864745497605709823400 : Int) * 27407526409077680958538123016103846732991448725747404906805428084546022284834634861391159787090925843260667779267106772648724692181638011857676723851713467908096 + (713598350603458574721419122718894782172124309977517711276433662589832007897823436318800342465307541833269198879386962141750593483448028564453125 : Int) * 1014850731504915579898953137505799082092326423150052139005950197489784200353436007210005876607264882609834027750519581945452523797007033127) * (82222579227233042875614369048311540198974346177242214720416284253638066854503904584173479361272777529782003337801320317946174076544914035573030171555140403724288 : Int) = (8268409511451651393940837334952697452692564666555089480364097452997242578736784831537004055172825667443533064458520861441496121284317097344664480870200294728975 : Int) * 1014850731504915579898953137505799082092326423150052139005950197489784200353436007210005876607264882609834027750519581945452523797007033127 * 27407526409077680958538123016103846732991448725747404906805428084546022284834634861391159787090925843260667779267106772648724692181638011857676723851713467908096 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogP6) / ((1 : Rat) - (q11EdgeS005G029082P02LogY ^ 2))))) = N3.frac (8268409511451651393940837334952697452692564666555089480364097452997242578736784831537004055172825667443533064458520861441496121284317097344664480870200294728975) (82222579227233042875614369048311540198974346177242214720416284253638066854503904584173479361272777529782003337801320317946174076544914035573030171555140403724288) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (82222579227233042875614369048311540198974346177242214720416284253638066854503904584173479361272777529782003337801320317946174076544914035573030171555140403724288 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1215830530101 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (82222579227233042875614369048311540198974346177242214720416284253638066854503904584173479361272777529782003337801320317946174076544914035573030171555140403724288 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((8268409511451651393940837334952697452692564666555089480364097452997242578736784831537004055172825667443533064458520861441496121284317097344664480870200294728975 : Int) * 1215830530101 + (1 : Int) * 82222579227233042875614369048311540198974346177242214720416284253638066854503904584173479361272777529782003337801320317946174076544914035573030171555140403724288) * (82222579227233042875614369048311540198974346177242214720416284253638066854503904584173479361272777529782003337801320317946174076544914035573030171555140403724288 : Int) = (8268409511519278071501239398916343570863312757790904054754185307352254877172638243371038778736590736150380313630977841257082069234293310998056879609011696264463 : Int) * 82222579227233042875614369048311540198974346177242214720416284253638066854503904584173479361272777529782003337801320317946174076544914035573030171555140403724288 * 1215830530101 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogP6) / ((1 : Rat) - (q11EdgeS005G029082P02LogY ^ 2))))) + ((q11EdgeS005G029082P02LogUp - q11EdgeS005G029082P02LogDown) / q11EdgeS005G029082P02LogDown)) = N3.frac (8268409511519278071501239398916343570863312757790904054754185307352254877172638243371038778736590736150380313630977841257082069234293310998056879609011696264463) (82222579227233042875614369048311540198974346177242214720416284253638066854503904584173479361272777529782003337801320317946174076544914035573030171555140403724288) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G029082P02LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (82222579227233042875614369048311540198974346177242214720416284253638066854503904584173479361272777529782003337801320317946174076544914035573030171555140403724288 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (39206781018845101774031815075069208240019963348981006012161390425509484698535873691641559296261204495326043766880664977048003233215767877375140271928377344000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((8268409511519278071501239398916343570863312757790904054754185307352254877172638243371038778736590736150380313630977841257082069234293310998056879609011696264463 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 82222579227233042875614369048311540198974346177242214720416284253638066854503904584173479361272777529782003337801320317946174076544914035573030171555140403724288) * (39206781018845101774031815075069208240019963348981006012161390425509484698535873691641559296261204495326043766880664977048003233215767877375140271928377344000000000000000000000 : Int) = (-23233384827711120780471207723690223503227437679974957118948942944771396797717574010330582544201612396973958137306873096917771797950466755554244422820070559212116437028939601573 : Int) * 82222579227233042875614369048311540198974346177242214720416284253638066854503904584173479361272777529782003337801320317946174076544914035573030171555140403724288 * 1000000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogP6) / ((1 : Rat) - (q11EdgeS005G029082P02LogY ^ 2))))) + ((q11EdgeS005G029082P02LogUp - q11EdgeS005G029082P02LogDown) / q11EdgeS005G029082P02LogDown)) + ((q11EdgeS005G029082P02LogK : Rat) * L2.lo)) = N3.frac (-23233384827711120780471207723690223503227437679974957118948942944771396797717574010330582544201612396973958137306873096917771797950466755554244422820070559212116437028939601573) (39206781018845101774031815075069208240019963348981006012161390425509484698535873691641559296261204495326043766880664977048003233215767877375140271928377344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (39206781018845101774031815075069208240019963348981006012161390425509484698535873691641559296261204495326043766880664977048003233215767877375140271928377344000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-651555065396 : Int) * 39206781018845101774031815075069208240019963348981006012161390425509484698535873691641559296261204495326043766880664977048003233215767877375140271928377344000000000000000000000 ≤ (-23233384827743369734878293268248904747868311957877950868250339346004365210001588347431431780384248126808073890661413329080514998066409893903252731947652967301664085540614072667 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-23233384827743369734878293268248904747868311957877950868250339346004365210001588347431431780384248126808073890661413329080514998066409893903252731947652967301664085540614072667 : Int) * 1099511627776 < ((-651555065396 : Int)+1) * 39206781018845101774031815075069208240019963348981006012161390425509484698535873691641559296261204495326043766880664977048003233215767877375140271928377344000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogP6) / ((1 : Rat) - (q11EdgeS005G029082P02LogY ^ 2))))) + ((q11EdgeS005G029082P02LogK : Rat) * L2.hi))) = N3.frac (-651555065396) 1099511627776 := root129_rdn_cert (-651555065396 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (39206781018845101774031815075069208240019963348981006012161390425509484698535873691641559296261204495326043766880664977048003233215767877375140271928377344000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-651555065395 : Int)-1) * 39206781018845101774031815075069208240019963348981006012161390425509484698535873691641559296261204495326043766880664977048003233215767877375140271928377344000000000000000000000 < (-23233384827711120780471207723690223503227437679974957118948942944771396797717574010330582544201612396973958137306873096917771797950466755554244422820070559212116437028939601573 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-23233384827711120780471207723690223503227437679974957118948942944771396797717574010330582544201612396973958137306873096917771797950466755554244422820070559212116437028939601573 : Int) * 1099511627776 ≤ (-651555065395 : Int) * 39206781018845101774031815075069208240019963348981006012161390425509484698535873691641559296261204495326043766880664977048003233215767877375140271928377344000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogP6) / ((1 : Rat) - (q11EdgeS005G029082P02LogY ^ 2))))) + ((q11EdgeS005G029082P02LogUp - q11EdgeS005G029082P02LogDown) / q11EdgeS005G029082P02LogDown)) + ((q11EdgeS005G029082P02LogK : Rat) * L2.lo))) = N3.frac (-651555065395) 1099511627776 := root129_rup_cert (-651555065395 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G029082P02LogPositive.lo = N3.frac (-162888766349) (274877906944) := by simp only [q11EdgeS005G029082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G029082P02LogPositive.hi = N3.frac (-651555065395) (1099511627776) := by simp only [q11EdgeS005G029082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-651555065396 : Int) * 274877906944 = (-162888766349 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogP6) / ((1 : Rat) - (q11EdgeS005G029082P02LogY ^ 2))))) + ((q11EdgeS005G029082P02LogK : Rat) * L2.hi))) = q11EdgeS005G029082P02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-651555065395 : Int) * 1099511627776 = (-651555065395 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G029082P02LogY * q11EdgeS005G029082P02LogP6) / ((1 : Rat) - (q11EdgeS005G029082P02LogY ^ 2))))) + ((q11EdgeS005G029082P02LogUp - q11EdgeS005G029082P02LogDown) / q11EdgeS005G029082P02LogDown)) + ((q11EdgeS005G029082P02LogK : Rat) * L2.lo))) = q11EdgeS005G029082P02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G029082P02LogValue : QI := ⟨((-162888766349 : Rat) / 274877906944), ((-651555065395 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G029082P02LogValue_exact : logI q11EdgeS005G029082P02LogArgument = q11EdgeS005G029082P02LogValue := by
  refine q11LogI082_exact q11EdgeS005G029082P02LogArgument q11EdgeS005G029082P02LogK q11EdgeS005G029082P02LogPositive q11EdgeS005G029082P02LogValue q11EdgeS005G029082P02LogK_exact q11EdgeS005G029082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P02LogArgument = N3.frac (2047471930643465930709826908914328121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (3703179249987585076227111978025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 3703179249987585076227111978025000000 < (2047471930643465930709826908914328121 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G029082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G029082P02LogPositive.lo = N3.frac (-162888766349) (274877906944) := by simp only [q11EdgeS005G029082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G029082P02LogPositive.hi = N3.frac (-651555065395) (1099511627776) := by simp only [q11EdgeS005G029082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G029082P02LogValue.lo = N3.frac (-162888766349) (274877906944) := by simp only [q11EdgeS005G029082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G029082P02LogValue.hi = N3.frac (-651555065395) (1099511627776) := by simp only [q11EdgeS005G029082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-162888766349 : Int) * 274877906944 = (-162888766349 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G029082P02LogPositive.lo = q11EdgeS005G029082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-651555065395 : Int) * 1099511627776 = (-651555065395 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G029082P02LogPositive.hi = q11EdgeS005G029082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G029082P02AtanMagnitude : Rat := ((931646885938669739 : Rat) / 1086050648250000000)
def q11EdgeS005G029082P02AtanReduced : Rat := ((931646885938669739 : Rat) / 1086050648250000000)
def q11EdgeS005G029082P02AtanRatio : Rat := ((468435599004678956 : Rat) / 7139143250816009217)
def q11EdgeS005G029082P02AtanDown : Rat := ((72144565513 : Rat) / 1099511627776)
def q11EdgeS005G029082P02AtanUp : Rat := ((36072282757 : Rat) / 549755813888)
def q11EdgeS005G029082P02AtanIndex : Nat := 3
theorem q11EdgeS005G029082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G029082P02AtanArgument = q11EdgeS005G029082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G029082P02AtanArgument = N3.frac (-931646885938669739) (1086050648250000000) := by simp only [q11EdgeS005G029082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1086050648250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-931646885938669739 : Int) * 1 < (0 : Int) * 1086050648250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G029082P02AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G029082P02AtanArgument) = N3.frac (931646885938669739) (1086050648250000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-931646885938669739) (1086050648250000000))
  have hBridge8 : q11EdgeS005G029082P02AtanMagnitude = N3.frac (931646885938669739) (1086050648250000000) := by simp only [q11EdgeS005G029082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (931646885938669739 : Int) * 1086050648250000000 = (931646885938669739 : Int) * 1086050648250000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G029082P02AtanArgument) = q11EdgeS005G029082P02AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G029082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G029082P02AtanMagnitude = q11EdgeS005G029082P02AtanReduced := by
  have hBridge1 : q11EdgeS005G029082P02AtanMagnitude = N3.frac (931646885938669739) (1086050648250000000) := by simp only [q11EdgeS005G029082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1086050648250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (931646885938669739 : Int) * 1 ≤ (1 : Int) * 1086050648250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G029082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G029082P02AtanReduced = N3.frac (931646885938669739) (1086050648250000000) := by simp only [q11EdgeS005G029082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (931646885938669739 : Int) * 1086050648250000000 = (931646885938669739 : Int) * 1086050648250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G029082P02AtanMagnitude = q11EdgeS005G029082P02AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G029082P02AtanIndex_exact : atIdx q11EdgeS005G029082P02AtanReduced = q11EdgeS005G029082P02AtanIndex := by
  have hBridge1 : q11EdgeS005G029082P02AtanReduced = N3.frac (931646885938669739) (1086050648250000000) := by simp only [q11EdgeS005G029082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (1086050648250000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 1086050648250000000 ≤ (931646885938669739 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G029082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (1086050648250000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 1086050648250000000 ≤ (931646885938669739 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G029082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (1086050648250000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 1086050648250000000 ≤ (931646885938669739 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G029082P02AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G029082P02AtanIndex]
theorem q11EdgeS005G029082P02AtanRatio_exact : (q11EdgeS005G029082P02AtanReduced - (q11EdgeS005G029082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G029082P02AtanReduced * ((q11EdgeS005G029082P02AtanIndex : Rat) / 4)) = q11EdgeS005G029082P02AtanRatio := by
  have hBridge1 : q11EdgeS005G029082P02AtanReduced = N3.frac (931646885938669739) (1086050648250000000) := by simp only [q11EdgeS005G029082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G029082P02AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G029082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G029082P02AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G029082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((931646885938669739 : Int) * 4 - (3 : Int) * 1086050648250000000) * (1086050648250000000 : Int) = (117108899751169739 : Int) * 1086050648250000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G029082P02AtanReduced - ((q11EdgeS005G029082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (117108899751169739) (1086050648250000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1448067531000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (931646885938669739 : Int) * (3 : Int) * (1448067531000000000 : Int) = (931646885938669739 : Int) * 1086050648250000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G029082P02AtanReduced * ((q11EdgeS005G029082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (931646885938669739) (1448067531000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1448067531000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1448067531000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1448067531000000000 + (931646885938669739 : Int) * 1) * (1448067531000000000 : Int) = (2379714416938669739 : Int) * 1 * 1448067531000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G029082P02AtanReduced * ((q11EdgeS005G029082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2379714416938669739) (1448067531000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1086050648250000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1448067531000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7139143250816009217 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2379714416938669739 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (117108899751169739 : Int) * 1448067531000000000 * (7139143250816009217 : Int) = (468435599004678956 : Int) * 1086050648250000000 * (2379714416938669739 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G029082P02AtanReduced - ((q11EdgeS005G029082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G029082P02AtanReduced * ((q11EdgeS005G029082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (468435599004678956) (7139143250816009217) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G029082P02AtanRatio = N3.frac (468435599004678956) (7139143250816009217) := by simp only [q11EdgeS005G029082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (7139143250816009217 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (7139143250816009217 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (468435599004678956 : Int) * 7139143250816009217 = (468435599004678956 : Int) * 7139143250816009217 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G029082P02AtanReduced - ((q11EdgeS005G029082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G029082P02AtanReduced * ((q11EdgeS005G029082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G029082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G029082P02AtanDown_exact : rdn q11EdgeS005G029082P02AtanRatio = q11EdgeS005G029082P02AtanDown := by
  have hBridge1 : q11EdgeS005G029082P02AtanRatio = N3.frac (468435599004678956) (7139143250816009217) := by simp only [q11EdgeS005G029082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (7139143250816009217 : Nat) := by decide +kernel
  have hInt3 : (72144565513 : Int) * 7139143250816009217 ≤ (468435599004678956 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (468435599004678956 : Int) * 1099511627776 < ((72144565513 : Int)+1) * 7139143250816009217 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G029082P02AtanRatio) = N3.frac (72144565513) 1099511627776 := root129_rdn_cert (72144565513 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G029082P02AtanDown = N3.frac (72144565513) (1099511627776) := by simp only [q11EdgeS005G029082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (72144565513 : Int) * 1099511627776 = (72144565513 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G029082P02AtanRatio) = q11EdgeS005G029082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G029082P02AtanUp_exact : rup q11EdgeS005G029082P02AtanRatio = q11EdgeS005G029082P02AtanUp := by
  have hBridge1 : q11EdgeS005G029082P02AtanRatio = N3.frac (468435599004678956) (7139143250816009217) := by simp only [q11EdgeS005G029082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (7139143250816009217 : Nat) := by decide +kernel
  have hInt3 : ((72144565514 : Int)-1) * 7139143250816009217 < (468435599004678956 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (468435599004678956 : Int) * 1099511627776 ≤ (72144565514 : Int) * 7139143250816009217 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G029082P02AtanRatio) = N3.frac (72144565514) 1099511627776 := root129_rup_cert (72144565514 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G029082P02AtanUp = N3.frac (36072282757) (549755813888) := by simp only [q11EdgeS005G029082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (72144565514 : Int) * 549755813888 = (36072282757 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G029082P02AtanRatio) = q11EdgeS005G029082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G029082P02AtanH0 : Rat := ((8934688221377895165189169549181904475200559882736730198474842074770638218571126243362239526666764020235339303257007400369813 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G029082P02AtanH1 : Rat := ((2460711625160974076168535834748565315812653268369634123415302150424903413255517625829459432699385083 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G029082P02AtanH2 : Rat := ((1220672174834364686796569309351007712661274146098555075148577778031781201013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G029082P02AtanH3 : Rat := ((144205864501832820454532440638449629215999047211679 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G029082P02AtanH4 : Rat := ((13251340470763384981189415 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G029082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G029082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G029082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G029082P02AtanP1 : Rat := ((5204838333059548953169 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G029082P02AtanP2 : Rat := ((27090342073286104237291612132377523755142561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G029082P02AtanP3 : Rat := ((141000850878735412121943415513131336742651568763313982387907725809 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G029082P02AtanP4 : Rat := ((733886633647655260642610927074084369709343607238116546920639974539997044353093433638721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G029082P02AtanP5 : Rat := ((3819761282929345896940206849202525185281557999546821846743292180062261839159073526844987510672126606094056849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G029082P02AtanP6 : Rat := ((19881239948527380840764574995631148242807714691258969521645709366781701148333637923052595024244050979622942846136326618310324704481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G029082P02AtanH6_exact : hsum (-q11EdgeS005G029082P02AtanDown ^ 2) 6 0 = q11EdgeS005G029082P02AtanH6 := by
  have hBridge1 : q11EdgeS005G029082P02AtanDown = N3.frac (72144565513) (1099511627776) := by simp only [q11EdgeS005G029082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72144565513 : Int) * (72144565513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5204838333059548953169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082P02AtanDown * q11EdgeS005G029082P02AtanDown) = N3.frac (5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P02AtanDown ^ 2) = (q11EdgeS005G029082P02AtanDown * q11EdgeS005G029082P02AtanDown) := pow_two q11EdgeS005G029082P02AtanDown
  have hBridge8 : (q11EdgeS005G029082P02AtanDown ^ 2) = N3.frac (5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P02AtanDown ^ 2)) = N3.frac (-5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G029082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G029082P02AtanH5_exact : hsum (-q11EdgeS005G029082P02AtanDown ^ 2) 5 1 = q11EdgeS005G029082P02AtanH5 := by
  have hBridge1 : q11EdgeS005G029082P02AtanDown = N3.frac (72144565513) (1099511627776) := by simp only [q11EdgeS005G029082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72144565513 : Int) * (72144565513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5204838333059548953169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082P02AtanDown * q11EdgeS005G029082P02AtanDown) = N3.frac (5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P02AtanDown ^ 2) = (q11EdgeS005G029082P02AtanDown * q11EdgeS005G029082P02AtanDown) := pow_two q11EdgeS005G029082P02AtanDown
  have hBridge8 : (q11EdgeS005G029082P02AtanDown ^ 2) = N3.frac (5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P02AtanDown ^ 2)) = N3.frac (-5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-5204838333059548953169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P02AtanDown ^ 2)) * q11EdgeS005G029082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G029082P02AtanDown ^ 2)) * q11EdgeS005G029082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G029082P02AtanDown ^ 2)) * q11EdgeS005G029082P02AtanH6)) = q11EdgeS005G029082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P02AtanDown ^ 2) 5 0 q11EdgeS005G029082P02AtanH6 q11EdgeS005G029082P02AtanH5 q11EdgeS005G029082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cfe151391e30d7d5 : q11EdgeS005G029082P02AtanH4 = N3.frac (13251340470763384981189415) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G029082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P02AtanH4_exact : hsum (-q11EdgeS005G029082P02AtanDown ^ 2) 4 2 = q11EdgeS005G029082P02AtanH4 := by
  have hBridge1 : q11EdgeS005G029082P02AtanDown = N3.frac (72144565513) (1099511627776) := by simp only [q11EdgeS005G029082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72144565513 : Int) * (72144565513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5204838333059548953169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082P02AtanDown * q11EdgeS005G029082P02AtanDown) = N3.frac (5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P02AtanDown ^ 2) = (q11EdgeS005G029082P02AtanDown * q11EdgeS005G029082P02AtanDown) := pow_two q11EdgeS005G029082P02AtanDown
  have hBridge8 : (q11EdgeS005G029082P02AtanDown ^ 2) = N3.frac (5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P02AtanDown ^ 2)) = N3.frac (-5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P02AtanH4 = N3.frac (13251340470763384981189415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cfe151391e30d7d5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5204838333059548953169 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5204838333059548953169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P02AtanDown ^ 2)) * q11EdgeS005G029082P02AtanH5) = N3.frac (-5204838333059548953169) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5204838333059548953169 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13251340470763384981189415 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G029082P02AtanDown ^ 2)) * q11EdgeS005G029082P02AtanH5)) = N3.frac (13251340470763384981189415) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13251340470763384981189415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13251340470763384981189415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G029082P02AtanDown ^ 2)) * q11EdgeS005G029082P02AtanH5)) = q11EdgeS005G029082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P02AtanDown ^ 2) 4 1 q11EdgeS005G029082P02AtanH5 q11EdgeS005G029082P02AtanH4 q11EdgeS005G029082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2b8b60f4c36bff88 : q11EdgeS005G029082P02AtanH3 = N3.frac (144205864501832820454532440638449629215999047211679) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G029082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P02AtanH3_exact : hsum (-q11EdgeS005G029082P02AtanDown ^ 2) 3 3 = q11EdgeS005G029082P02AtanH3 := by
  have hBridge1 : q11EdgeS005G029082P02AtanDown = N3.frac (72144565513) (1099511627776) := by simp only [q11EdgeS005G029082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72144565513 : Int) * (72144565513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5204838333059548953169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082P02AtanDown * q11EdgeS005G029082P02AtanDown) = N3.frac (5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P02AtanDown ^ 2) = (q11EdgeS005G029082P02AtanDown * q11EdgeS005G029082P02AtanDown) := pow_two q11EdgeS005G029082P02AtanDown
  have hBridge8 : (q11EdgeS005G029082P02AtanDown ^ 2) = N3.frac (5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P02AtanDown ^ 2)) = N3.frac (-5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P02AtanH3 = N3.frac (144205864501832820454532440638449629215999047211679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2b8b60f4c36bff88
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P02AtanH4 = N3.frac (13251340470763384981189415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cfe151391e30d7d5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5204838333059548953169 : Int) * (13251340470763384981189415 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-68971084846652635376051114351769961419753506135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P02AtanDown ^ 2)) * q11EdgeS005G029082P02AtanH4) = N3.frac (-68971084846652635376051114351769961419753506135) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-68971084846652635376051114351769961419753506135 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144205864501832820454532440638449629215999047211679 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G029082P02AtanDown ^ 2)) * q11EdgeS005G029082P02AtanH4)) = N3.frac (144205864501832820454532440638449629215999047211679) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144205864501832820454532440638449629215999047211679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144205864501832820454532440638449629215999047211679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G029082P02AtanDown ^ 2)) * q11EdgeS005G029082P02AtanH4)) = q11EdgeS005G029082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P02AtanDown ^ 2) 3 2 q11EdgeS005G029082P02AtanH4 q11EdgeS005G029082P02AtanH3 q11EdgeS005G029082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7423ad30f4040c66 : q11EdgeS005G029082P02AtanH2 = N3.frac (1220672174834364686796569309351007712661274146098555075148577778031781201013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G029082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P02AtanH2_exact : hsum (-q11EdgeS005G029082P02AtanDown ^ 2) 2 4 = q11EdgeS005G029082P02AtanH2 := by
  have hBridge1 : q11EdgeS005G029082P02AtanDown = N3.frac (72144565513) (1099511627776) := by simp only [q11EdgeS005G029082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72144565513 : Int) * (72144565513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5204838333059548953169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082P02AtanDown * q11EdgeS005G029082P02AtanDown) = N3.frac (5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P02AtanDown ^ 2) = (q11EdgeS005G029082P02AtanDown * q11EdgeS005G029082P02AtanDown) := pow_two q11EdgeS005G029082P02AtanDown
  have hBridge8 : (q11EdgeS005G029082P02AtanDown ^ 2) = N3.frac (5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P02AtanDown ^ 2)) = N3.frac (-5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P02AtanH2 = N3.frac (1220672174834364686796569309351007712661274146098555075148577778031781201013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7423ad30f4040c66
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P02AtanH3 = N3.frac (144205864501832820454532440638449629215999047211679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2b8b60f4c36bff88
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5204838333059548953169 : Int) * (144205864501832820454532440638449629215999047211679 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-750568211411130720931171732766963761434438887249772565939063892800860751 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P02AtanDown ^ 2)) * q11EdgeS005G029082P02AtanH3) = N3.frac (-750568211411130720931171732766963761434438887249772565939063892800860751) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-750568211411130720931171732766963761434438887249772565939063892800860751 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220672174834364686796569309351007712661274146098555075148577778031781201013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G029082P02AtanDown ^ 2)) * q11EdgeS005G029082P02AtanH3)) = N3.frac (1220672174834364686796569309351007712661274146098555075148577778031781201013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220672174834364686796569309351007712661274146098555075148577778031781201013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220672174834364686796569309351007712661274146098555075148577778031781201013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G029082P02AtanDown ^ 2)) * q11EdgeS005G029082P02AtanH3)) = q11EdgeS005G029082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P02AtanDown ^ 2) 2 3 q11EdgeS005G029082P02AtanH3 q11EdgeS005G029082P02AtanH2 q11EdgeS005G029082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ec040b5817f082d1 : q11EdgeS005G029082P02AtanH1 = N3.frac (2460711625160974076168535834748565315812653268369634123415302150424903413255517625829459432699385083) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G029082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P02AtanH1_exact : hsum (-q11EdgeS005G029082P02AtanDown ^ 2) 1 5 = q11EdgeS005G029082P02AtanH1 := by
  have hBridge1 : q11EdgeS005G029082P02AtanDown = N3.frac (72144565513) (1099511627776) := by simp only [q11EdgeS005G029082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72144565513 : Int) * (72144565513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5204838333059548953169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082P02AtanDown * q11EdgeS005G029082P02AtanDown) = N3.frac (5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P02AtanDown ^ 2) = (q11EdgeS005G029082P02AtanDown * q11EdgeS005G029082P02AtanDown) := pow_two q11EdgeS005G029082P02AtanDown
  have hBridge8 : (q11EdgeS005G029082P02AtanDown ^ 2) = N3.frac (5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P02AtanDown ^ 2)) = N3.frac (-5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P02AtanH1 = N3.frac (2460711625160974076168535834748565315812653268369634123415302150424903413255517625829459432699385083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ec040b5817f082d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P02AtanH2 = N3.frac (1220672174834364686796569309351007712661274146098555075148577778031781201013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7423ad30f4040c66
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5204838333059548953169 : Int) * (1220672174834364686796569309351007712661274146098555075148577778031781201013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-6353401327677068997714235877267376553470454952299825873530906609760370021122209447061777712360197 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P02AtanDown ^ 2)) * q11EdgeS005G029082P02AtanH2) = N3.frac (-6353401327677068997714235877267376553470454952299825873530906609760370021122209447061777712360197) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-6353401327677068997714235877267376553470454952299825873530906609760370021122209447061777712360197 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2460711625160974076168535834748565315812653268369634123415302150424903413255517625829459432699385083 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G029082P02AtanDown ^ 2)) * q11EdgeS005G029082P02AtanH2)) = N3.frac (2460711625160974076168535834748565315812653268369634123415302150424903413255517625829459432699385083) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2460711625160974076168535834748565315812653268369634123415302150424903413255517625829459432699385083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2460711625160974076168535834748565315812653268369634123415302150424903413255517625829459432699385083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G029082P02AtanDown ^ 2)) * q11EdgeS005G029082P02AtanH2)) = q11EdgeS005G029082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P02AtanDown ^ 2) 1 4 q11EdgeS005G029082P02AtanH2 q11EdgeS005G029082P02AtanH1 q11EdgeS005G029082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ede3f7010fac48bb : q11EdgeS005G029082P02AtanH0 = N3.frac (8934688221377895165189169549181904475200559882736730198474842074770638218571126243362239526666764020235339303257007400369813) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G029082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P02AtanH0_exact : hsum (-q11EdgeS005G029082P02AtanDown ^ 2) 0 6 = q11EdgeS005G029082P02AtanH0 := by
  have hBridge1 : q11EdgeS005G029082P02AtanDown = N3.frac (72144565513) (1099511627776) := by simp only [q11EdgeS005G029082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72144565513 : Int) * (72144565513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5204838333059548953169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G029082P02AtanDown * q11EdgeS005G029082P02AtanDown) = N3.frac (5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P02AtanDown ^ 2) = (q11EdgeS005G029082P02AtanDown * q11EdgeS005G029082P02AtanDown) := pow_two q11EdgeS005G029082P02AtanDown
  have hBridge8 : (q11EdgeS005G029082P02AtanDown ^ 2) = N3.frac (5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P02AtanDown ^ 2)) = N3.frac (-5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P02AtanH0 = N3.frac (8934688221377895165189169549181904475200559882736730198474842074770638218571126243362239526666764020235339303257007400369813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ede3f7010fac48bb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P02AtanH1 = N3.frac (2460711625160974076168535834748565315812653268369634123415302150424903413255517625829459432699385083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ec040b5817f082d1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5204838333059548953169 : Int) * (2460711625160974076168535834748565315812653268369634123415302150424903413255517625829459432699385083 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-12807606193243097968590381808531669351870689416529273483392595642705791717228496029481622448913565690065187628562664178027 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P02AtanDown ^ 2)) * q11EdgeS005G029082P02AtanH1) = N3.frac (-12807606193243097968590381808531669351870689416529273483392595642705791717228496029481622448913565690065187628562664178027) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-12807606193243097968590381808531669351870689416529273483392595642705791717228496029481622448913565690065187628562664178027 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8934688221377895165189169549181904475200559882736730198474842074770638218571126243362239526666764020235339303257007400369813 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G029082P02AtanDown ^ 2)) * q11EdgeS005G029082P02AtanH1)) = N3.frac (8934688221377895165189169549181904475200559882736730198474842074770638218571126243362239526666764020235339303257007400369813) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8934688221377895165189169549181904475200559882736730198474842074770638218571126243362239526666764020235339303257007400369813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8934688221377895165189169549181904475200559882736730198474842074770638218571126243362239526666764020235339303257007400369813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G029082P02AtanDown ^ 2)) * q11EdgeS005G029082P02AtanH1)) = q11EdgeS005G029082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P02AtanDown ^ 2) 0 5 q11EdgeS005G029082P02AtanH1 q11EdgeS005G029082P02AtanH0 q11EdgeS005G029082P02AtanH1_exact hBridge33
theorem q11EdgeS005G029082P02AtanP0_exact : (q11EdgeS005G029082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G029082P02AtanP0 := by
  have hBridge1 : q11EdgeS005G029082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G029082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1128fb02a03b5ca8 : q11EdgeS005G029082P02AtanP1 = N3.frac (5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G029082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P02AtanP1_exact : (q11EdgeS005G029082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G029082P02AtanP1 := by
  have hBridge1 : q11EdgeS005G029082P02AtanP1 = N3.frac (5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1128fb02a03b5ca8
  have hBridge2 : q11EdgeS005G029082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P02AtanDown = N3.frac (72144565513) (1099511627776) := by simp only [q11EdgeS005G029082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72144565513 : Int) * (72144565513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5204838333059548953169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G029082P02AtanDown * q11EdgeS005G029082P02AtanDown) = N3.frac (5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P02AtanDown ^ 2) = (q11EdgeS005G029082P02AtanDown * q11EdgeS005G029082P02AtanDown) := pow_two q11EdgeS005G029082P02AtanDown
  have hBridge10 : (q11EdgeS005G029082P02AtanDown ^ 2) = N3.frac (5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5204838333059548953169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5204838333059548953169 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P02AtanP0 * (q11EdgeS005G029082P02AtanDown ^ 2)) = N3.frac (5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5204838333059548953169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5204838333059548953169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P02AtanP0 * (q11EdgeS005G029082P02AtanDown ^ 2)) = q11EdgeS005G029082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P02AtanDown ^ 2) 0 q11EdgeS005G029082P02AtanP0 q11EdgeS005G029082P02AtanP1 q11EdgeS005G029082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_da517883c49186e6 : q11EdgeS005G029082P02AtanP2 = N3.frac (27090342073286104237291612132377523755142561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G029082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P02AtanP2_exact : (q11EdgeS005G029082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G029082P02AtanP2 := by
  have hBridge1 : q11EdgeS005G029082P02AtanP2 = N3.frac (27090342073286104237291612132377523755142561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_da517883c49186e6
  have hBridge2 : q11EdgeS005G029082P02AtanP1 = N3.frac (5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1128fb02a03b5ca8
  have hBridge3 : q11EdgeS005G029082P02AtanDown = N3.frac (72144565513) (1099511627776) := by simp only [q11EdgeS005G029082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72144565513 : Int) * (72144565513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5204838333059548953169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G029082P02AtanDown * q11EdgeS005G029082P02AtanDown) = N3.frac (5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P02AtanDown ^ 2) = (q11EdgeS005G029082P02AtanDown * q11EdgeS005G029082P02AtanDown) := pow_two q11EdgeS005G029082P02AtanDown
  have hBridge10 : (q11EdgeS005G029082P02AtanDown ^ 2) = N3.frac (5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5204838333059548953169 : Int) * (5204838333059548953169 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (27090342073286104237291612132377523755142561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P02AtanP1 * (q11EdgeS005G029082P02AtanDown ^ 2)) = N3.frac (27090342073286104237291612132377523755142561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27090342073286104237291612132377523755142561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (27090342073286104237291612132377523755142561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P02AtanP1 * (q11EdgeS005G029082P02AtanDown ^ 2)) = q11EdgeS005G029082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P02AtanDown ^ 2) 1 q11EdgeS005G029082P02AtanP1 q11EdgeS005G029082P02AtanP2 q11EdgeS005G029082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_da1fd58edf60227a : q11EdgeS005G029082P02AtanP3 = N3.frac (141000850878735412121943415513131336742651568763313982387907725809) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G029082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P02AtanP3_exact : (q11EdgeS005G029082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G029082P02AtanP3 := by
  have hBridge1 : q11EdgeS005G029082P02AtanP3 = N3.frac (141000850878735412121943415513131336742651568763313982387907725809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_da1fd58edf60227a
  have hBridge2 : q11EdgeS005G029082P02AtanP2 = N3.frac (27090342073286104237291612132377523755142561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_da517883c49186e6
  have hBridge3 : q11EdgeS005G029082P02AtanDown = N3.frac (72144565513) (1099511627776) := by simp only [q11EdgeS005G029082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72144565513 : Int) * (72144565513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5204838333059548953169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G029082P02AtanDown * q11EdgeS005G029082P02AtanDown) = N3.frac (5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P02AtanDown ^ 2) = (q11EdgeS005G029082P02AtanDown * q11EdgeS005G029082P02AtanDown) := pow_two q11EdgeS005G029082P02AtanDown
  have hBridge10 : (q11EdgeS005G029082P02AtanDown ^ 2) = N3.frac (5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27090342073286104237291612132377523755142561 : Int) * (5204838333059548953169 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (141000850878735412121943415513131336742651568763313982387907725809 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P02AtanP2 * (q11EdgeS005G029082P02AtanDown ^ 2)) = N3.frac (141000850878735412121943415513131336742651568763313982387907725809) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (141000850878735412121943415513131336742651568763313982387907725809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (141000850878735412121943415513131336742651568763313982387907725809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P02AtanP2 * (q11EdgeS005G029082P02AtanDown ^ 2)) = q11EdgeS005G029082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P02AtanDown ^ 2) 2 q11EdgeS005G029082P02AtanP2 q11EdgeS005G029082P02AtanP3 q11EdgeS005G029082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5aaa78bd89fa7a1a : q11EdgeS005G029082P02AtanP4 = N3.frac (733886633647655260642610927074084369709343607238116546920639974539997044353093433638721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G029082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P02AtanP4_exact : (q11EdgeS005G029082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G029082P02AtanP4 := by
  have hBridge1 : q11EdgeS005G029082P02AtanP4 = N3.frac (733886633647655260642610927074084369709343607238116546920639974539997044353093433638721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5aaa78bd89fa7a1a
  have hBridge2 : q11EdgeS005G029082P02AtanP3 = N3.frac (141000850878735412121943415513131336742651568763313982387907725809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_da1fd58edf60227a
  have hBridge3 : q11EdgeS005G029082P02AtanDown = N3.frac (72144565513) (1099511627776) := by simp only [q11EdgeS005G029082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72144565513 : Int) * (72144565513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5204838333059548953169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G029082P02AtanDown * q11EdgeS005G029082P02AtanDown) = N3.frac (5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P02AtanDown ^ 2) = (q11EdgeS005G029082P02AtanDown * q11EdgeS005G029082P02AtanDown) := pow_two q11EdgeS005G029082P02AtanDown
  have hBridge10 : (q11EdgeS005G029082P02AtanDown ^ 2) = N3.frac (5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (141000850878735412121943415513131336742651568763313982387907725809 : Int) * (5204838333059548953169 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (733886633647655260642610927074084369709343607238116546920639974539997044353093433638721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P02AtanP3 * (q11EdgeS005G029082P02AtanDown ^ 2)) = N3.frac (733886633647655260642610927074084369709343607238116546920639974539997044353093433638721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (733886633647655260642610927074084369709343607238116546920639974539997044353093433638721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (733886633647655260642610927074084369709343607238116546920639974539997044353093433638721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P02AtanP3 * (q11EdgeS005G029082P02AtanDown ^ 2)) = q11EdgeS005G029082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P02AtanDown ^ 2) 3 q11EdgeS005G029082P02AtanP3 q11EdgeS005G029082P02AtanP4 q11EdgeS005G029082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_73907e7ca7ccd69d : q11EdgeS005G029082P02AtanP5 = N3.frac (3819761282929345896940206849202525185281557999546821846743292180062261839159073526844987510672126606094056849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G029082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P02AtanP5_exact : (q11EdgeS005G029082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G029082P02AtanP5 := by
  have hBridge1 : q11EdgeS005G029082P02AtanP5 = N3.frac (3819761282929345896940206849202525185281557999546821846743292180062261839159073526844987510672126606094056849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_73907e7ca7ccd69d
  have hBridge2 : q11EdgeS005G029082P02AtanP4 = N3.frac (733886633647655260642610927074084369709343607238116546920639974539997044353093433638721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5aaa78bd89fa7a1a
  have hBridge3 : q11EdgeS005G029082P02AtanDown = N3.frac (72144565513) (1099511627776) := by simp only [q11EdgeS005G029082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72144565513 : Int) * (72144565513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5204838333059548953169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G029082P02AtanDown * q11EdgeS005G029082P02AtanDown) = N3.frac (5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P02AtanDown ^ 2) = (q11EdgeS005G029082P02AtanDown * q11EdgeS005G029082P02AtanDown) := pow_two q11EdgeS005G029082P02AtanDown
  have hBridge10 : (q11EdgeS005G029082P02AtanDown ^ 2) = N3.frac (5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (733886633647655260642610927074084369709343607238116546920639974539997044353093433638721 : Int) * (5204838333059548953169 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3819761282929345896940206849202525185281557999546821846743292180062261839159073526844987510672126606094056849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P02AtanP4 * (q11EdgeS005G029082P02AtanDown ^ 2)) = N3.frac (3819761282929345896940206849202525185281557999546821846743292180062261839159073526844987510672126606094056849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3819761282929345896940206849202525185281557999546821846743292180062261839159073526844987510672126606094056849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3819761282929345896940206849202525185281557999546821846743292180062261839159073526844987510672126606094056849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P02AtanP4 * (q11EdgeS005G029082P02AtanDown ^ 2)) = q11EdgeS005G029082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P02AtanDown ^ 2) 4 q11EdgeS005G029082P02AtanP4 q11EdgeS005G029082P02AtanP5 q11EdgeS005G029082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e87b7136df662d09 : q11EdgeS005G029082P02AtanP6 = N3.frac (19881239948527380840764574995631148242807714691258969521645709366781701148333637923052595024244050979622942846136326618310324704481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G029082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P02AtanP6_exact : (q11EdgeS005G029082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G029082P02AtanP6 := by
  have hBridge1 : q11EdgeS005G029082P02AtanP6 = N3.frac (19881239948527380840764574995631148242807714691258969521645709366781701148333637923052595024244050979622942846136326618310324704481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e87b7136df662d09
  have hBridge2 : q11EdgeS005G029082P02AtanP5 = N3.frac (3819761282929345896940206849202525185281557999546821846743292180062261839159073526844987510672126606094056849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_73907e7ca7ccd69d
  have hBridge3 : q11EdgeS005G029082P02AtanDown = N3.frac (72144565513) (1099511627776) := by simp only [q11EdgeS005G029082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72144565513 : Int) * (72144565513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5204838333059548953169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G029082P02AtanDown * q11EdgeS005G029082P02AtanDown) = N3.frac (5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P02AtanDown ^ 2) = (q11EdgeS005G029082P02AtanDown * q11EdgeS005G029082P02AtanDown) := pow_two q11EdgeS005G029082P02AtanDown
  have hBridge10 : (q11EdgeS005G029082P02AtanDown ^ 2) = N3.frac (5204838333059548953169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3819761282929345896940206849202525185281557999546821846743292180062261839159073526844987510672126606094056849 : Int) * (5204838333059548953169 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (19881239948527380840764574995631148242807714691258969521645709366781701148333637923052595024244050979622942846136326618310324704481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P02AtanP5 * (q11EdgeS005G029082P02AtanDown ^ 2)) = N3.frac (19881239948527380840764574995631148242807714691258969521645709366781701148333637923052595024244050979622942846136326618310324704481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19881239948527380840764574995631148242807714691258969521645709366781701148333637923052595024244050979622942846136326618310324704481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (19881239948527380840764574995631148242807714691258969521645709366781701148333637923052595024244050979622942846136326618310324704481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P02AtanP5 * (q11EdgeS005G029082P02AtanDown ^ 2)) = q11EdgeS005G029082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P02AtanDown ^ 2) 5 q11EdgeS005G029082P02AtanP5 q11EdgeS005G029082P02AtanP6 q11EdgeS005G029082P02AtanP5_exact hBridge19
def q11EdgeS005G029082P02AtanSeries : QI := ⟨((10130386845706391713054662809803270246212965637431505591542119845929155782635914213134519027014719114882171537725773112032237971412154819887737026661311624027727 : Rat) / (45045 * 2 ^ 520)), ((10130386845847020816364933047076032633456448162331479078404568456462501573329555423991133715589298717828785605209688771584853165233160155867124994124786769813937 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G029082P02AtanShifted : QI := ⟨((10454525097812724403671275132320019897239731074420699022756325665684135926510281158467871444547158037083356955007982757093030243195574399385755326723359690964014311803613763359 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10454525097826135840082644708065893734190906991631018939061715019157877780870549561913699032144304387121937317040941099623003402031397454996843988626569259359293118351940888801 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G029082P02AtanPositive : QI := ⟨((10454525097812724403671275132320019897239731074420699022756325665684135926510281158467871444547158037083356955007982757093030243195574399385755326723359690964014311803613763359 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10454525097826135840082644708065893734190906991631018939061715019157877780870549561913699032144304387121937317040941099623003402031397454996843988626569259359293118351940888801 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G029082P02AtanValue : QI := ⟨((-779578248093 : Rat) / 1099511627776), ((-779578248091 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_09cca295708342ce : q11EdgeS005G029082P02AtanSeries.lo = N3.frac (10130386845706391713054662809803270246212965637431505591542119845929155782635914213134519027014719114882171537725773112032237971412154819887737026661311624027727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G029082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f506ac52a8376e31 : q11EdgeS005G029082P02AtanSeries.hi = N3.frac (10130386845847020816364933047076032633456448162331479078404568456462501573329555423991133715589298717828785605209688771584853165233160155867124994124786769813937) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G029082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P02AtanSeries_exact : atser q11EdgeS005G029082P02AtanRatio = q11EdgeS005G029082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G029082P02AtanRatio q11EdgeS005G029082P02AtanDown q11EdgeS005G029082P02AtanUp q11EdgeS005G029082P02AtanH0 q11EdgeS005G029082P02AtanP6 q11EdgeS005G029082P02AtanSeries
    q11EdgeS005G029082P02AtanDown_exact q11EdgeS005G029082P02AtanUp_exact q11EdgeS005G029082P02AtanH0_exact q11EdgeS005G029082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P02AtanDown = N3.frac (72144565513) (1099511627776) := by simp only [q11EdgeS005G029082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G029082P02AtanUp = N3.frac (36072282757) (549755813888) := by simp only [q11EdgeS005G029082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G029082P02AtanH0 = N3.frac (8934688221377895165189169549181904475200559882736730198474842074770638218571126243362239526666764020235339303257007400369813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ede3f7010fac48bb
  have hBridge7 : q11EdgeS005G029082P02AtanP6 = N3.frac (19881239948527380840764574995631148242807714691258969521645709366781701148333637923052595024244050979622942846136326618310324704481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e87b7136df662d09
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (72144565513 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G029082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (72144565513 : Int) * (8934688221377895165189169549181904475200559882736730198474842074770638218571126243362239526666764020235339303257007400369813 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (644589199725427004875035999579018582965214676274379629535273736745619153408526230514440670922008467377579694041608944672305794406059069 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G029082P02AtanDown * q11EdgeS005G029082P02AtanH0) = N3.frac (644589199725427004875035999579018582965214676274379629535273736745619153408526230514440670922008467377579694041608944672305794406059069) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (72144565513 : Int) * (19881239948527380840764574995631148242807714691258969521645709366781701148333637923052595024244050979622942846136326618310324704481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1434323417946206374940840901781913063186656003605345295103239150987140184465543471921289194671232759199919228200936894643854966006731869163753 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G029082P02AtanDown * q11EdgeS005G029082P02AtanP6) = N3.frac (1434323417946206374940840901781913063186656003605345295103239150987140184465543471921289194671232759199919228200936894643854966006731869163753) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1434323417946206374940840901781913063186656003605345295103239150987140184465543471921289194671232759199919228200936894643854966006731869163753 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1434323417946206374940840901781913063186656003605345295103239150987140184465543471921289194671232759199919228200936894643854966006731869163753 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G029082P02AtanDown * q11EdgeS005G029082P02AtanP6) / (13 : Rat)) = N3.frac (1434323417946206374940840901781913063186656003605345295103239150987140184465543471921289194671232759199919228200936894643854966006731869163753) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((644589199725427004875035999579018582965214676274379629535273736745619153408526230514440670922008467377579694041608944672305794406059069 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1434323417946206374940840901781913063186656003605345295103239150987140184465543471921289194671232759199919228200936894643854966006731869163753 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10130386845706391713054662809803270246212965637431505591542119845929155782635914213134519027014719114882171537725773112032237971412154819887737026661311624027727 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G029082P02AtanDown * q11EdgeS005G029082P02AtanH0) - ((q11EdgeS005G029082P02AtanDown * q11EdgeS005G029082P02AtanP6) / (13 : Rat))) = N3.frac (10130386845706391713054662809803270246212965637431505591542119845929155782635914213134519027014719114882171537725773112032237971412154819887737026661311624027727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((644589199725427004875035999579018582965214676274379629535273736745619153408526230514440670922008467377579694041608944672305794406059069 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1434323417946206374940840901781913063186656003605345295103239150987140184465543471921289194671232759199919228200936894643854966006731869163753 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10130386845706401652915949177013448586240414986089033475068224830972050848083230554015997373230979529416290609368794367472489403904834701802651453313164928836017 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G029082P02AtanDown * q11EdgeS005G029082P02AtanH0) + ((q11EdgeS005G029082P02AtanDown * q11EdgeS005G029082P02AtanP6) / (13 : Rat))) = N3.frac (10130386845706401652915949177013448586240414986089033475068224830972050848083230554015997373230979529416290609368794367472489403904834701802651453313164928836017) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((36072282757 : Int) * 1099511627776 - (72144565513 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G029082P02AtanUp - q11EdgeS005G029082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((10130386845706401652915949177013448586240414986089033475068224830972050848083230554015997373230979529416290609368794367472489403904834701802651453313164928836017 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10130386845847020816364933047076032633456448162331479078404568456462501573329555423991133715589298717828785605209688771584853165233160155867124994124786769813937 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G029082P02AtanDown * q11EdgeS005G029082P02AtanH0) + ((q11EdgeS005G029082P02AtanDown * q11EdgeS005G029082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G029082P02AtanUp - q11EdgeS005G029082P02AtanDown)) = N3.frac (10130386845847020816364933047076032633456448162331479078404568456462501573329555423991133715589298717828785605209688771584853165233160155867124994124786769813937) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G029082P02AtanSeries.lo = N3.frac (10130386845706391713054662809803270246212965637431505591542119845929155782635914213134519027014719114882171537725773112032237971412154819887737026661311624027727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09cca295708342ce
  have hBridge52 : q11EdgeS005G029082P02AtanSeries.hi = N3.frac (10130386845847020816364933047076032633456448162331479078404568456462501573329555423991133715589298717828785605209688771584853165233160155867124994124786769813937) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f506ac52a8376e31
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (10130386845706391713054662809803270246212965637431505591542119845929155782635914213134519027014719114882171537725773112032237971412154819887737026661311624027727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10130386845706391713054662809803270246212965637431505591542119845929155782635914213134519027014719114882171537725773112032237971412154819887737026661311624027727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G029082P02AtanDown * q11EdgeS005G029082P02AtanH0) - ((q11EdgeS005G029082P02AtanDown * q11EdgeS005G029082P02AtanP6) / (13 : Rat))) = q11EdgeS005G029082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (10130386845847020816364933047076032633456448162331479078404568456462501573329555423991133715589298717828785605209688771584853165233160155867124994124786769813937 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10130386845847020816364933047076032633456448162331479078404568456462501573329555423991133715589298717828785605209688771584853165233160155867124994124786769813937 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G029082P02AtanDown * q11EdgeS005G029082P02AtanH0) + ((q11EdgeS005G029082P02AtanDown * q11EdgeS005G029082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G029082P02AtanUp - q11EdgeS005G029082P02AtanDown)) = q11EdgeS005G029082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_09d43f89feffb689 : q11EdgeS005G029082P02AtanShifted.lo = N3.frac (10454525097812724403671275132320019897239731074420699022756325665684135926510281158467871444547158037083356955007982757093030243195574399385755326723359690964014311803613763359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G029082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b549401871676ef7 : q11EdgeS005G029082P02AtanShifted.hi = N3.frac (10454525097826135840082644708065893734190906991631018939061715019157877780870549561913699032144304387121937317040941099623003402031397454996843988626569259359293118351940888801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G029082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P02AtanShifted_exact : atanS q11EdgeS005G029082P02AtanReduced = q11EdgeS005G029082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G029082P02AtanReduced q11EdgeS005G029082P02AtanRatio q11EdgeS005G029082P02AtanIndex q11EdgeS005G029082P02AtanSeries q11EdgeS005G029082P02AtanShifted
    q11EdgeS005G029082P02AtanIndex_exact q11EdgeS005G029082P02AtanRatio_exact q11EdgeS005G029082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G029082P02AtanSeries.lo = N3.frac (10130386845706391713054662809803270246212965637431505591542119845929155782635914213134519027014719114882171537725773112032237971412154819887737026661311624027727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09cca295708342ce
  have hBridge9 : q11EdgeS005G029082P02AtanSeries.hi = N3.frac (10130386845847020816364933047076032633456448162331479078404568456462501573329555423991133715589298717828785605209688771584853165233160155867124994124786769813937) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f506ac52a8376e31
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (10130386845706391713054662809803270246212965637431505591542119845929155782635914213134519027014719114882171537725773112032237971412154819887737026661311624027727 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10454525097812724403671275132320019897239731074420699022756325665684135926510281158467871444547158037083356955007982757093030243195574399385755326723359690964014311803613763359 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G029082P02AtanSeries.lo) = N3.frac (10454525097812724403671275132320019897239731074420699022756325665684135926510281158467871444547158037083356955007982757093030243195574399385755326723359690964014311803613763359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (10130386845847020816364933047076032633456448162331479078404568456462501573329555423991133715589298717828785605209688771584853165233160155867124994124786769813937 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10454525097826135840082644708065893734190906991631018939061715019157877780870549561913699032144304387121937317040941099623003402031397454996843988626569259359293118351940888801 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G029082P02AtanSeries.hi) = N3.frac (10454525097826135840082644708065893734190906991631018939061715019157877780870549561913699032144304387121937317040941099623003402031397454996843988626569259359293118351940888801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G029082P02AtanShifted.lo = N3.frac (10454525097812724403671275132320019897239731074420699022756325665684135926510281158467871444547158037083356955007982757093030243195574399385755326723359690964014311803613763359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09d43f89feffb689
  have hBridge21 : q11EdgeS005G029082P02AtanShifted.hi = N3.frac (10454525097826135840082644708065893734190906991631018939061715019157877780870549561913699032144304387121937317040941099623003402031397454996843988626569259359293118351940888801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b549401871676ef7
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (10454525097812724403671275132320019897239731074420699022756325665684135926510281158467871444547158037083356955007982757093030243195574399385755326723359690964014311803613763359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10454525097812724403671275132320019897239731074420699022756325665684135926510281158467871444547158037083356955007982757093030243195574399385755326723359690964014311803613763359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G029082P02AtanSeries.lo) = q11EdgeS005G029082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (10454525097826135840082644708065893734190906991631018939061715019157877780870549561913699032144304387121937317040941099623003402031397454996843988626569259359293118351940888801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10454525097826135840082644708065893734190906991631018939061715019157877780870549561913699032144304387121937317040941099623003402031397454996843988626569259359293118351940888801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G029082P02AtanSeries.hi) = q11EdgeS005G029082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G029082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_be456a0efbe862d8 : q11EdgeS005G029082P02AtanPositive.lo = N3.frac (10454525097812724403671275132320019897239731074420699022756325665684135926510281158467871444547158037083356955007982757093030243195574399385755326723359690964014311803613763359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G029082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e4fc5a20f28df122 : q11EdgeS005G029082P02AtanPositive.hi = N3.frac (10454525097826135840082644708065893734190906991631018939061715019157877780870549561913699032144304387121937317040941099623003402031397454996843988626569259359293118351940888801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G029082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P02AtanPositive_exact : atanP q11EdgeS005G029082P02AtanMagnitude = q11EdgeS005G029082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G029082P02AtanMagnitude q11EdgeS005G029082P02AtanReduced q11EdgeS005G029082P02AtanShifted q11EdgeS005G029082P02AtanPositive
    q11EdgeS005G029082P02AtanReduced_exact q11EdgeS005G029082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P02AtanMagnitude = N3.frac (931646885938669739) (1086050648250000000) := by simp only [q11EdgeS005G029082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1086050648250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (931646885938669739 : Int) * 1 ≤ (1 : Int) * 1086050648250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G029082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G029082P02AtanShifted.lo = N3.frac (10454525097812724403671275132320019897239731074420699022756325665684135926510281158467871444547158037083356955007982757093030243195574399385755326723359690964014311803613763359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09d43f89feffb689
  have hBridge10 : q11EdgeS005G029082P02AtanShifted.hi = N3.frac (10454525097826135840082644708065893734190906991631018939061715019157877780870549561913699032144304387121937317040941099623003402031397454996843988626569259359293118351940888801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b549401871676ef7
  have hBridge11 : q11EdgeS005G029082P02AtanPositive.lo = N3.frac (10454525097812724403671275132320019897239731074420699022756325665684135926510281158467871444547158037083356955007982757093030243195574399385755326723359690964014311803613763359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be456a0efbe862d8
  have hBridge12 : q11EdgeS005G029082P02AtanPositive.hi = N3.frac (10454525097826135840082644708065893734190906991631018939061715019157877780870549561913699032144304387121937317040941099623003402031397454996843988626569259359293118351940888801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4fc5a20f28df122
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (10454525097812724403671275132320019897239731074420699022756325665684135926510281158467871444547158037083356955007982757093030243195574399385755326723359690964014311803613763359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10454525097812724403671275132320019897239731074420699022756325665684135926510281158467871444547158037083356955007982757093030243195574399385755326723359690964014311803613763359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G029082P02AtanShifted.lo = q11EdgeS005G029082P02AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (10454525097826135840082644708065893734190906991631018939061715019157877780870549561913699032144304387121937317040941099623003402031397454996843988626569259359293118351940888801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10454525097826135840082644708065893734190906991631018939061715019157877780870549561913699032144304387121937317040941099623003402031397454996843988626569259359293118351940888801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G029082P02AtanShifted.hi = q11EdgeS005G029082P02AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G029082P02AtanValue_exact : atanI q11EdgeS005G029082P02AtanArgument = q11EdgeS005G029082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G029082P02AtanArgument q11EdgeS005G029082P02AtanMagnitude q11EdgeS005G029082P02AtanPositive q11EdgeS005G029082P02AtanValue
    q11EdgeS005G029082P02AtanMagnitude_exact q11EdgeS005G029082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P02AtanArgument = N3.frac (-931646885938669739) (1086050648250000000) := by simp only [q11EdgeS005G029082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1086050648250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-931646885938669739 : Int) * 1 < (0 : Int) * 1086050648250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G029082P02AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G029082P02AtanPositive.lo = N3.frac (10454525097812724403671275132320019897239731074420699022756325665684135926510281158467871444547158037083356955007982757093030243195574399385755326723359690964014311803613763359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be456a0efbe862d8
  have hBridge10 : q11EdgeS005G029082P02AtanPositive.hi = N3.frac (10454525097826135840082644708065893734190906991631018939061715019157877780870549561913699032144304387121937317040941099623003402031397454996843988626569259359293118351940888801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4fc5a20f28df122
  have hBridge11 : (-q11EdgeS005G029082P02AtanPositive.hi) = N3.frac (-10454525097826135840082644708065893734190906991631018939061715019157877780870549561913699032144304387121937317040941099623003402031397454996843988626569259359293118351940888801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (10454525097826135840082644708065893734190906991631018939061715019157877780870549561913699032144304387121937317040941099623003402031397454996843988626569259359293118351940888801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-779578248093 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-10454525097826135840082644708065893734190906991631018939061715019157877780870549561913699032144304387121937317040941099623003402031397454996843988626569259359293118351940888801 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8460210840475189714166643826088442932209778230601230234295415856077992905372042885435072809906259371071607426833281611074952345051233140224988868746526464142454905480281063424 rfl
  have hInt14 : (-10454525097826135840082644708065893734190906991631018939061715019157877780870549561913699032144304387121937317040941099623003402031397454996843988626569259359293118351940888801 : Int) * 1099511627776 < ((-779578248093 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6284777152792981339307769163271477448950085865799755109932070111511041780532813647036617320975775904814561641819312728786066787059707612783729483779817727857545094519718936575 rfl
  have hBridge15 : (rdn (-q11EdgeS005G029082P02AtanPositive.hi)) = N3.frac (-779578248093) 1099511627776 := root129_rdn_cert (-779578248093 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G029082P02AtanPositive.lo) = N3.frac (-10454525097812724403671275132320019897239731074420699022756325665684135926510281158467871444547158037083356955007982757093030243195574399385755326723359690964014311803613763359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (10454525097812724403671275132320019897239731074420699022756325665684135926510281158467871444547158037083356955007982757093030243195574399385755326723359690964014311803613763359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-779578248091 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-10454525097812724403671275132320019897239731074420699022756325665684135926510281158467871444547158037083356955007982757093030243195574399385755326723359690964014311803613763359 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8461253126686296842560502618446772320298578256850976849442076249768393632449764627348994542440798354230854114110445212378338228598557431871941221371587053448220609948644540415 rfl
  have hInt19 : (-10454525097812724403671275132320019897239731074420699022756325665684135926510281158467871444547158037083356955007982757093030243195574399385755326723359690964014311803613763359 : Int) * 1099511627776 ≤ (-779578248091 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6283734866581874210913910370913148060861285839550008494785409717820641053455091905122695588441236921655314954542149127482680903512383321136777131154757138551779390051355459584 rfl
  have hBridge20 : (rup (-q11EdgeS005G029082P02AtanPositive.lo)) = N3.frac (-779578248091) 1099511627776 := root129_rup_cert (-779578248091 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G029082P02AtanValue.lo = N3.frac (-779578248093) (1099511627776) := by simp only [q11EdgeS005G029082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G029082P02AtanValue.hi = N3.frac (-779578248091) (1099511627776) := by simp only [q11EdgeS005G029082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-779578248093 : Int) * 1099511627776 = (-779578248093 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G029082P02AtanPositive.hi)) = q11EdgeS005G029082P02AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-779578248091 : Int) * 1099511627776 = (-779578248091 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G029082P02AtanPositive.lo)) = q11EdgeS005G029082P02AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G029082P02 : EV := ⟨⟨((15628689119 : Rat) / 68719476736), ((250059025907 : Rat) / 1099511627776)⟩, ⟨((-162888766349 : Rat) / 549755813888), ((-651555065395 : Rat) / 2199023255552)⟩, ⟨((-779578248093 : Rat) / 1099511627776), ((-779578248091 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G029082P02AtU_exact : edge q11EdgeS005G029082P02U q11EdgeS005G029082Y = q11EdgeS005G029082P02 := by
  refine q11Edge082_exact q11EdgeS005G029082P02U q11EdgeS005G029082Y q11EdgeS005G029082P02LogArgument q11EdgeS005G029082P02AtanArgument q11EdgeS005G029082P02LogValue q11EdgeS005G029082P02AtanValue q11EdgeS005G029082P02
    q11EdgeS005G029082P02LogArgument_exact q11EdgeS005G029082P02AtanArgument_exact q11EdgeS005G029082P02LogValue_exact q11EdgeS005G029082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P02U = N3.frac (-931646885938669739) (1924364635402445000) := by simp only [q11EdgeS005G029082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G029082Y = N3.frac (217210129650000) (384872927080489) := by simp only [q11EdgeS005G029082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1924364635402445000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-931646885938669739 : Int) * 1 < (0 : Int) * 1924364635402445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G029082P02U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (384872927080489 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 384872927080489 ≤ (217210129650000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G029082P02LogValue.lo = N3.frac (-162888766349) (274877906944) := by simp only [q11EdgeS005G029082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G029082P02LogValue.hi = N3.frac (-651555065395) (1099511627776) := by simp only [q11EdgeS005G029082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-162888766349 : Int) * (549755813888 : Int) = (-162888766349 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P02LogValue.lo) = N3.frac (-162888766349) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-651555065395 : Int) * (2199023255552 : Int) = (-651555065395 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P02LogValue.hi) = N3.frac (-651555065395) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G029082P02AtanValue.lo = N3.frac (-779578248093) (1099511627776) := by simp only [q11EdgeS005G029082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G029082P02AtanValue.hi = N3.frac (-779578248091) (1099511627776) := by simp only [q11EdgeS005G029082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-651555065395 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2850578320947 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P02LogValue.hi) - (1 : Rat)) = N3.frac (-2850578320947) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (4231722585411822117600624640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-931646885938669739 : Int) * (-2850578320947 : Int) * (4231722585411822117600624640000 : Int) = (2655732415834554408617378722833 : Int) * 1924364635402445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P02LogValue.hi) - (1 : Rat))) = N3.frac (2655732415834554408617378722833) (4231722585411822117600624640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (217210129650000 : Int) * (-779578248093 : Int) * (26448266158823888235003904 : Int) = (-10583268271287524703590625 : Int) * 384872927080489 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G029082Y * q11EdgeS005G029082P02AtanValue.lo) = N3.frac (-10583268271287524703590625) (26448266158823888235003904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4231722585411822117600624640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (4231722585411822117600624640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((2655732415834554408617378722833 : Int) * 26448266158823888235003904 + (-10583268271287524703590625 : Int) * 4231722585411822117600624640000) * (4231722585411822117600624640000 : Int) = (962409492428550456042878722833 : Int) * 4231722585411822117600624640000 * 26448266158823888235003904 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P02AtanValue.lo)) = N3.frac (962409492428550456042878722833) (4231722585411822117600624640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-162888766349 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-712644580237 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P02LogValue.lo) - (1 : Rat)) = N3.frac (-712644580237) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1057930646352955529400156160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-931646885938669739 : Int) * (-712644580237 : Int) * (1057930646352955529400156160000 : Int) = (663933103958871513875829348143 : Int) * 1924364635402445000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P02LogValue.lo) - (1 : Rat))) = N3.frac (663933103958871513875829348143) (1057930646352955529400156160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (217210129650000 : Int) * (-779578248091 : Int) * (26448266158823888235003904 : Int) = (-10583268271260373437384375 : Int) * 384872927080489 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G029082Y * q11EdgeS005G029082P02AtanValue.hi) = N3.frac (-10583268271260373437384375) (26448266158823888235003904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1057930646352955529400156160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1057930646352955529400156160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((663933103958871513875829348143 : Int) * 26448266158823888235003904 + (-10583268271260373437384375 : Int) * 1057930646352955529400156160000) * (1057930646352955529400156160000 : Int) = (240602373108456576380454348143 : Int) * 1057930646352955529400156160000 * 26448266158823888235003904 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P02AtanValue.hi)) = N3.frac (240602373108456576380454348143) (1057930646352955529400156160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4231722585411822117600624640000 : Nat) := by decide +kernel
  have hInt79 : (250059025904 : Int) * 4231722585411822117600624640000 ≤ (962409492428550456042878722833 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (962409492428550456042878722833 : Int) * 1099511627776 < ((250059025904 : Int)+1) * 4231722585411822117600624640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P02AtanValue.lo))) = N3.frac (250059025904) 1099511627776 := root129_rdn_cert (250059025904 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1057930646352955529400156160000 : Nat) := by decide +kernel
  have hInt83 : ((250059025907 : Int)-1) * 1057930646352955529400156160000 < (240602373108456576380454348143 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (240602373108456576380454348143 : Int) * 1099511627776 ≤ (250059025907 : Int) * 1057930646352955529400156160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P02AtanValue.hi))) = N3.frac (250059025907) 1099511627776 := root129_rup_cert (250059025907 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G029082P02.g.lo = N3.frac (15628689119) (68719476736) := by simp only [q11EdgeS005G029082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250059025904 : Int) * 68719476736 = (15628689119 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P02AtanValue.lo))) = q11EdgeS005G029082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G029082P02.g.hi = N3.frac (250059025907) (1099511627776) := by simp only [q11EdgeS005G029082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (250059025907 : Int) * 1099511627776 = (250059025907 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P02AtanValue.hi))) = q11EdgeS005G029082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G029082P02.l.lo = N3.frac (-162888766349) (549755813888) := by simp only [q11EdgeS005G029082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-162888766349 : Int) * 549755813888 = (-162888766349 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P02LogValue.lo) = q11EdgeS005G029082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G029082P02.l.hi = N3.frac (-651555065395) (2199023255552) := by simp only [q11EdgeS005G029082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-651555065395 : Int) * 2199023255552 = (-651555065395 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P02LogValue.hi) = q11EdgeS005G029082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G029082P02.a.lo = N3.frac (-779578248093) (1099511627776) := by simp only [q11EdgeS005G029082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-779578248093 : Int) * 1099511627776 = (-779578248093 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G029082P02AtanValue.lo = q11EdgeS005G029082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G029082P02.a.hi = N3.frac (-779578248091) (1099511627776) := by simp only [q11EdgeS005G029082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-779578248091 : Int) * 1099511627776 = (-779578248091 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G029082P02AtanValue.hi = q11EdgeS005G029082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G029082P02_exact : edge (q11EdgeS005G029082X - pinnedEdge 2) q11EdgeS005G029082Y = q11EdgeS005G029082P02 := by
  rw [q11EdgeS005G029082P02U_exact]
  exact q11EdgeS005G029082P02AtU_exact

end Li2Lean.P0.Q11Data
end
