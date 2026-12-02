/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G016.Coordinates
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

def q11EdgeS005G016082P01U : Rat := ((19762639350766648927 : Rat) / 84067708776148802500)
def q11EdgeS005G016082P01LogArgument : Rat := ((8134486203933518814761568705477270251329 : Rat) / 7067379658871366388646303622184006250000)
def q11EdgeS005G016082P01AtanArgument : Rat := ((19762639350766648927 : Rat) / 87999569827500000000)
theorem q11EdgeS005G016082P01U_exact : q11EdgeS005G016082X - pinnedEdge 1 = q11EdgeS005G016082P01U := by
  have hBridge1 : q11EdgeS005G016082X = N3.frac (102576060283644899729) (168135417552297605000) := by simp only [q11EdgeS005G016082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (84067708776148802500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((102576060283644899729 : Int) * 32 - (12 : Int) * 168135417552297605000) * (84067708776148802500 : Int) = (19762639350766648927 : Int) * 168135417552297605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G016082X - pinnedEdge 1) = N3.frac (19762639350766648927) (84067708776148802500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G016082P01U = N3.frac (19762639350766648927) (84067708776148802500) := by simp only [q11EdgeS005G016082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (84067708776148802500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (84067708776148802500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (19762639350766648927 : Int) * 84067708776148802500 = (19762639350766648927 : Int) * 84067708776148802500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G016082X - pinnedEdge 1) = q11EdgeS005G016082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G016082P01LogArgument_exact : q11EdgeS005G016082P01U ^ 2 + q11EdgeS005G016082Y ^ 2 = q11EdgeS005G016082P01LogArgument := by
  have hBridge1 : q11EdgeS005G016082P01U = N3.frac (19762639350766648927) (84067708776148802500) := by simp only [q11EdgeS005G016082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (84067708776148802500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (84067708776148802500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (7067379658871366388646303622184006250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (19762639350766648927 : Int) * (19762639350766648927 : Int) * (7067379658871366388646303622184006250000 : Int) = (390561914108470435005318705477270251329 : Int) * 84067708776148802500 * 84067708776148802500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P01U * q11EdgeS005G016082P01U) = N3.frac (390561914108470435005318705477270251329) (7067379658871366388646303622184006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P01U ^ 2) = (q11EdgeS005G016082P01U * q11EdgeS005G016082P01U) := pow_two q11EdgeS005G016082P01U
  have hBridge8 : (q11EdgeS005G016082P01U ^ 2) = N3.frac (390561914108470435005318705477270251329) (7067379658871366388646303622184006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082Y = N3.frac (35199827931000000) (33627083510459521) := by simp only [q11EdgeS005G016082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1130780745419418622183408579549441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (35199827931000000 : Int) * (35199827931000000 : Int) * (1130780745419418622183408579549441 : Int) = (1239027886372007740761000000000000 : Int) * 33627083510459521 * 33627083510459521 := by decide +kernel
  have hBridge14 : (q11EdgeS005G016082Y * q11EdgeS005G016082Y) = N3.frac (1239027886372007740761000000000000) (1130780745419418622183408579549441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G016082Y ^ 2) = (q11EdgeS005G016082Y * q11EdgeS005G016082Y) := pow_two q11EdgeS005G016082Y
  have hBridge16 : (q11EdgeS005G016082Y ^ 2) = N3.frac (1239027886372007740761000000000000) (1130780745419418622183408579549441) := hBridge15.trans hBridge14
  have hInt17 : (7067379658871366388646303622184006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1130780745419418622183408579549441 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (7067379658871366388646303622184006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((390561914108470435005318705477270251329 : Int) * 1130780745419418622183408579549441 + (1239027886372007740761000000000000 : Int) * 7067379658871366388646303622184006250000) * (7067379658871366388646303622184006250000 : Int) = (8134486203933518814761568705477270251329 : Int) * 7067379658871366388646303622184006250000 * 1130780745419418622183408579549441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G016082P01U ^ 2) + (q11EdgeS005G016082Y ^ 2)) = N3.frac (8134486203933518814761568705477270251329) (7067379658871366388646303622184006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G016082P01LogArgument = N3.frac (8134486203933518814761568705477270251329) (7067379658871366388646303622184006250000) := by simp only [q11EdgeS005G016082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (7067379658871366388646303622184006250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (7067379658871366388646303622184006250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8134486203933518814761568705477270251329 : Int) * 7067379658871366388646303622184006250000 = (8134486203933518814761568705477270251329 : Int) * 7067379658871366388646303622184006250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G016082P01U ^ 2) + (q11EdgeS005G016082Y ^ 2)) = q11EdgeS005G016082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G016082P01AtanArgument_exact : q11EdgeS005G016082P01U / q11EdgeS005G016082Y = q11EdgeS005G016082P01AtanArgument := by
  have hBridge1 : q11EdgeS005G016082P01U = N3.frac (19762639350766648927) (84067708776148802500) := by simp only [q11EdgeS005G016082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082Y = N3.frac (35199827931000000) (33627083510459521) := by simp only [q11EdgeS005G016082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (84067708776148802500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (87999569827500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (35199827931000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (19762639350766648927 : Int) * 33627083510459521 * (87999569827500000000 : Int) = (19762639350766648927 : Int) * 84067708776148802500 * (35199827931000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P01U / q11EdgeS005G016082Y) = N3.frac (19762639350766648927) (87999569827500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G016082P01AtanArgument = N3.frac (19762639350766648927) (87999569827500000000) := by simp only [q11EdgeS005G016082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (87999569827500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (87999569827500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (19762639350766648927 : Int) * 87999569827500000000 = (19762639350766648927 : Int) * 87999569827500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G016082P01U / q11EdgeS005G016082Y) = q11EdgeS005G016082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G016082P01LogK : Int := 0
def q11EdgeS005G016082P01LogDown : Rat := ((316381834531 : Rat) / 274877906944)
def q11EdgeS005G016082P01LogUp : Rat := ((1265527338125 : Rat) / 1099511627776)
def q11EdgeS005G016082P01LogY : Rat := ((41503927587 : Rat) / 591259741475)
theorem q11EdgeS005G016082P01LogK_exact : logRed q11EdgeS005G016082P01LogArgument = q11EdgeS005G016082P01LogK := by
  have hBridge1 : q11EdgeS005G016082P01LogArgument = N3.frac (8134486203933518814761568705477270251329) (7067379658871366388646303622184006250000) := by simp only [q11EdgeS005G016082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (7067379658871366388646303622184006250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (1359916955934546587798997198423237332769 : Int) * 8134486203933518814761568705477270251329 + (-1565251373280748803650946554060803827878 : Int) * 7067379658871366388646303622184006250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G016082P01LogArgument.num = (8134486203933518814761568705477270251329 : Int) ∧ q11EdgeS005G016082P01LogArgument.den = (7067379658871366388646303622184006250000 : Nat) := N3.canonical hInt2 (1359916955934546587798997198423237332769) (-1565251373280748803650946554060803827878) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 8134486203933518814761568705477270251329 := by decide +kernel
  have hInt6 : (8134486203933518814761568705477270251329 : Nat) < 2 ^ (132 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 8134486203933518814761568705477270251329 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 7067379658871366388646303622184006250000 := by decide +kernel
  have hInt9 : (7067379658871366388646303622184006250000 : Nat) < 2 ^ (132 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 7067379658871366388646303622184006250000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (7067379658871366388646303622184006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (7067379658871366388646303622184006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8134486203933518814761568705477270251329 : Int) * 1 * (7067379658871366388646303622184006250000 : Int) = (8134486203933518814761568705477270251329 : Int) * 7067379658871366388646303622184006250000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G016082P01LogArgument / pow2z (0 : Int)) = N3.frac (8134486203933518814761568705477270251329) (7067379658871366388646303622184006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (7067379658871366388646303622184006250000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (8134486203933518814761568705477270251329 : Int) * 3 ≤ (4 : Int) * 7067379658871366388646303622184006250000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G016082P01LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (7067379658871366388646303622184006250000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 7067379658871366388646303622184006250000 ≤ (8134486203933518814761568705477270251329 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G016082P01LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 132 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G016082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G016082P01LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 8134486203933518814761568705477270251329 : Int) - (Nat.log2 7067379658871366388646303622184006250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G016082P01LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G016082P01LogDown_exact : rdn (q11EdgeS005G016082P01LogArgument / pow2z q11EdgeS005G016082P01LogK) = q11EdgeS005G016082P01LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G016082P01LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G016082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G016082P01LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P01LogArgument = N3.frac (8134486203933518814761568705477270251329) (7067379658871366388646303622184006250000) := by simp only [q11EdgeS005G016082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (7067379658871366388646303622184006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7067379658871366388646303622184006250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8134486203933518814761568705477270251329 : Int) * 1 * (7067379658871366388646303622184006250000 : Int) = (8134486203933518814761568705477270251329 : Int) * 7067379658871366388646303622184006250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P01LogArgument / pow2z q11EdgeS005G016082P01LogK) = N3.frac (8134486203933518814761568705477270251329) (7067379658871366388646303622184006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7067379658871366388646303622184006250000 : Nat) := by decide +kernel
  have hInt17 : (1265527338124 : Int) * 7067379658871366388646303622184006250000 ≤ (8134486203933518814761568705477270251329 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (8134486203933518814761568705477270251329 : Int) * 1099511627776 < ((1265527338124 : Int)+1) * 7067379658871366388646303622184006250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G016082P01LogArgument / pow2z q11EdgeS005G016082P01LogK)) = N3.frac (1265527338124) 1099511627776 := root129_rdn_cert (1265527338124 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G016082P01LogDown = N3.frac (316381834531) (274877906944) := by simp only [q11EdgeS005G016082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1265527338124 : Int) * 274877906944 = (316381834531 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G016082P01LogArgument / pow2z q11EdgeS005G016082P01LogK)) = q11EdgeS005G016082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G016082P01LogUp_exact : rup (q11EdgeS005G016082P01LogArgument / pow2z q11EdgeS005G016082P01LogK) = q11EdgeS005G016082P01LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G016082P01LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G016082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G016082P01LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P01LogArgument = N3.frac (8134486203933518814761568705477270251329) (7067379658871366388646303622184006250000) := by simp only [q11EdgeS005G016082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (7067379658871366388646303622184006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7067379658871366388646303622184006250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8134486203933518814761568705477270251329 : Int) * 1 * (7067379658871366388646303622184006250000 : Int) = (8134486203933518814761568705477270251329 : Int) * 7067379658871366388646303622184006250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P01LogArgument / pow2z q11EdgeS005G016082P01LogK) = N3.frac (8134486203933518814761568705477270251329) (7067379658871366388646303622184006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7067379658871366388646303622184006250000 : Nat) := by decide +kernel
  have hInt17 : ((1265527338125 : Int)-1) * 7067379658871366388646303622184006250000 < (8134486203933518814761568705477270251329 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (8134486203933518814761568705477270251329 : Int) * 1099511627776 ≤ (1265527338125 : Int) * 7067379658871366388646303622184006250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G016082P01LogArgument / pow2z q11EdgeS005G016082P01LogK)) = N3.frac (1265527338125) 1099511627776 := root129_rup_cert (1265527338125 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G016082P01LogUp = N3.frac (1265527338125) (1099511627776) := by simp only [q11EdgeS005G016082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1265527338125 : Int) * 1099511627776 = (1265527338125 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G016082P01LogArgument / pow2z q11EdgeS005G016082P01LogK)) = q11EdgeS005G016082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G016082P01LogY_exact : logCoordinate q11EdgeS005G016082P01LogDown = q11EdgeS005G016082P01LogY := by
  have hBridge1 : q11EdgeS005G016082P01LogDown = N3.frac (316381834531) (274877906944) := by simp only [q11EdgeS005G016082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((316381834531 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (41503927587 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G016082P01LogDown - (1 : Rat)) = N3.frac (41503927587) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((316381834531 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (591259741475 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G016082P01LogDown + (1 : Rat)) = N3.frac (591259741475) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (591259741475 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (591259741475 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (41503927587 : Int) * 274877906944 * (591259741475 : Int) = (41503927587 : Int) * 274877906944 * (591259741475 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G016082P01LogDown - (1 : Rat)) / (q11EdgeS005G016082P01LogDown + (1 : Rat))) = N3.frac (41503927587) (591259741475) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G016082P01LogDown = ((q11EdgeS005G016082P01LogDown - (1 : Rat)) / (q11EdgeS005G016082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G016082P01LogDown = N3.frac (41503927587) (591259741475) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G016082P01LogY = N3.frac (41503927587) (591259741475) := by simp only [q11EdgeS005G016082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (591259741475 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (591259741475 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (41503927587 : Int) * 591259741475 = (41503927587 : Int) * 591259741475 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G016082P01LogDown = q11EdgeS005G016082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G016082P01LogH0 : Rat := ((402706523738150589352277746709125211714267460312330401046325352587456206945966336286847064125272383364821566624450115068 : Rat) / 402044214301287193921159062086600408749874070510067177298302272618628624187528681227639124701180615642154407501220703125)
def q11EdgeS005G016082P01LogH1 : Rat := ((1153463362228070046287347581806267383854850567247972771071379163621680285639716262570791203574541 : Rat) / 3450153782091860349310817626617587428397329016970125344799861146482135794842148460899505615234375)
def q11EdgeS005G016082P01LogH2 : Rat := ((660271113454140093615771551027364465017586499325015517074552327831262688 : Rat) / 3289732460222060118427299729709030579857822675274865984716126747314453125)
def q11EdgeS005G016082P01LogH3 : Rat := ((1349502955331004072827229573543974152359626308327 : Rat) / 9410310678914436473089919505482289999743748828125)
def q11EdgeS005G016082P01LogH4 : Rat := ((3860972084826244643714996 : Rat) / 34609220107019299682386875)
def q11EdgeS005G016082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G016082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G016082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G016082P01LogP1 : Rat := ((1722576005146939642569 : Rat) / 349588081889083835175625)
def q11EdgeS005G016082P01LogP2 : Rat := ((2967268093507989429966863172248305476919761 : Rat) / 122211826998888785364804149421847922074594140625)
def q11EdgeS005G016082P01LogP3 : Rat := ((5111344818714968180921008481818273848496357095829319760432906009 : Rat) / 42723798184702079460094801684532864673478216562011246554754892822265625)
def q11EdgeS005G016082P01LogP4 : Rat := ((8804679938750538303501915537576378413480224557697686564553819429752133962668432297121 : Rat) / 14935730658406321858488387994015529993062030376494049111687710590831756687628348315582275390625)
def q11EdgeS005G016082P01LogP5 : Rat := ((15166730395490303485580256087338660419959303897716044407969247062147540833609753214727170212803535347743849 : Rat) / 5221353432484249271703364442683122191556806110520352951926003540501670443993878976982326294820527475872135162353515625)
def q11EdgeS005G016082P01LogP6 : Rat := ((26125845855804350937682145841481258423302149179272719948938699867935629988189871401293585469530422867115060325160283292628308081 : Rat) / 1825322931327152700180936892923257697481109598755037231891530152935263599005045481362331129429896824450809793278912008680920660495758056640625)
theorem q11EdgeS005G016082P01LogH6_exact : hsum (q11EdgeS005G016082P01LogY ^ 2) 6 0 = q11EdgeS005G016082P01LogH6 := by
  have hBridge1 : q11EdgeS005G016082P01LogY = N3.frac (41503927587) (591259741475) := by simp only [q11EdgeS005G016082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (591259741475 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (591259741475 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (349588081889083835175625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (41503927587 : Int) * (41503927587 : Int) * (349588081889083835175625 : Int) = (1722576005146939642569 : Int) * 591259741475 * 591259741475 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogY) = N3.frac (1722576005146939642569) (349588081889083835175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P01LogY ^ 2) = (q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogY) := pow_two q11EdgeS005G016082P01LogY
  have hBridge8 : (q11EdgeS005G016082P01LogY ^ 2) = N3.frac (1722576005146939642569) (349588081889083835175625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G016082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G016082P01LogH5_exact : hsum (q11EdgeS005G016082P01LogY ^ 2) 5 1 = q11EdgeS005G016082P01LogH5 := by
  have hBridge1 : q11EdgeS005G016082P01LogY = N3.frac (41503927587) (591259741475) := by simp only [q11EdgeS005G016082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (591259741475 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (591259741475 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (349588081889083835175625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (41503927587 : Int) * (41503927587 : Int) * (349588081889083835175625 : Int) = (1722576005146939642569 : Int) * 591259741475 * 591259741475 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogY) = N3.frac (1722576005146939642569) (349588081889083835175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P01LogY ^ 2) = (q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogY) := pow_two q11EdgeS005G016082P01LogY
  have hBridge8 : (q11EdgeS005G016082P01LogY ^ 2) = N3.frac (1722576005146939642569) (349588081889083835175625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (349588081889083835175625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1722576005146939642569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 349588081889083835175625 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P01LogY ^ 2) * q11EdgeS005G016082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G016082P01LogY ^ 2) * q11EdgeS005G016082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G016082P01LogY ^ 2) * q11EdgeS005G016082P01LogH6)) = q11EdgeS005G016082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P01LogY ^ 2) 5 0 q11EdgeS005G016082P01LogH6 q11EdgeS005G016082P01LogH5 q11EdgeS005G016082P01LogH6_exact hBridge32
theorem q11EdgeS005G016082P01LogH4_exact : hsum (q11EdgeS005G016082P01LogY ^ 2) 4 2 = q11EdgeS005G016082P01LogH4 := by
  have hBridge1 : q11EdgeS005G016082P01LogY = N3.frac (41503927587) (591259741475) := by simp only [q11EdgeS005G016082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (591259741475 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (591259741475 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (349588081889083835175625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (41503927587 : Int) * (41503927587 : Int) * (349588081889083835175625 : Int) = (1722576005146939642569 : Int) * 591259741475 * 591259741475 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogY) = N3.frac (1722576005146939642569) (349588081889083835175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P01LogY ^ 2) = (q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogY) := pow_two q11EdgeS005G016082P01LogY
  have hBridge8 : (q11EdgeS005G016082P01LogY ^ 2) = N3.frac (1722576005146939642569) (349588081889083835175625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P01LogH4 = N3.frac (3860972084826244643714996) (34609220107019299682386875) := by simp only [q11EdgeS005G016082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (349588081889083835175625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3845468900779922186931875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1722576005146939642569 : Int) * (1 : Int) * (3845468900779922186931875 : Int) = (1722576005146939642569 : Int) * 349588081889083835175625 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P01LogY ^ 2) * q11EdgeS005G016082P01LogH5) = N3.frac (1722576005146939642569) (3845468900779922186931875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3845468900779922186931875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (34609220107019299682386875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3845468900779922186931875 + (1722576005146939642569 : Int) * 9) * (34609220107019299682386875 : Int) = (3860972084826244643714996 : Int) * 9 * 3845468900779922186931875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G016082P01LogY ^ 2) * q11EdgeS005G016082P01LogH5)) = N3.frac (3860972084826244643714996) (34609220107019299682386875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34609220107019299682386875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (34609220107019299682386875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3860972084826244643714996 : Int) * 34609220107019299682386875 = (3860972084826244643714996 : Int) * 34609220107019299682386875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G016082P01LogY ^ 2) * q11EdgeS005G016082P01LogH5)) = q11EdgeS005G016082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P01LogY ^ 2) 4 1 q11EdgeS005G016082P01LogH5 q11EdgeS005G016082P01LogH4 q11EdgeS005G016082P01LogH5_exact hBridge32
theorem q11EdgeS005G016082P01LogH3_exact : hsum (q11EdgeS005G016082P01LogY ^ 2) 3 3 = q11EdgeS005G016082P01LogH3 := by
  have hBridge1 : q11EdgeS005G016082P01LogY = N3.frac (41503927587) (591259741475) := by simp only [q11EdgeS005G016082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (591259741475 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (591259741475 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (349588081889083835175625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (41503927587 : Int) * (41503927587 : Int) * (349588081889083835175625 : Int) = (1722576005146939642569 : Int) * 591259741475 * 591259741475 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogY) = N3.frac (1722576005146939642569) (349588081889083835175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P01LogY ^ 2) = (q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogY) := pow_two q11EdgeS005G016082P01LogY
  have hBridge8 : (q11EdgeS005G016082P01LogY ^ 2) = N3.frac (1722576005146939642569) (349588081889083835175625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P01LogH3 = N3.frac (1349502955331004072827229573543974152359626308327) (9410310678914436473089919505482289999743748828125) := by simp only [q11EdgeS005G016082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P01LogH4 = N3.frac (3860972084826244643714996) (34609220107019299682386875) := by simp only [q11EdgeS005G016082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (349588081889083835175625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (34609220107019299682386875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1344330096987776639012845643640327142820535546875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1722576005146939642569 : Int) * (3860972084826244643714996 : Int) * (1344330096987776639012845643640327142820535546875 : Int) = (738979763318204830626275700521001362727251636 : Int) * 349588081889083835175625 * 34609220107019299682386875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P01LogY ^ 2) * q11EdgeS005G016082P01LogH4) = N3.frac (738979763318204830626275700521001362727251636) (1344330096987776639012845643640327142820535546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1344330096987776639012845643640327142820535546875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9410310678914436473089919505482289999743748828125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1344330096987776639012845643640327142820535546875 + (738979763318204830626275700521001362727251636 : Int) * 7) * (9410310678914436473089919505482289999743748828125 : Int) = (1349502955331004072827229573543974152359626308327 : Int) * 7 * 1344330096987776639012845643640327142820535546875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G016082P01LogY ^ 2) * q11EdgeS005G016082P01LogH4)) = N3.frac (1349502955331004072827229573543974152359626308327) (9410310678914436473089919505482289999743748828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9410310678914436473089919505482289999743748828125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9410310678914436473089919505482289999743748828125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1349502955331004072827229573543974152359626308327 : Int) * 9410310678914436473089919505482289999743748828125 = (1349502955331004072827229573543974152359626308327 : Int) * 9410310678914436473089919505482289999743748828125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G016082P01LogY ^ 2) * q11EdgeS005G016082P01LogH4)) = q11EdgeS005G016082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P01LogY ^ 2) 3 2 q11EdgeS005G016082P01LogH4 q11EdgeS005G016082P01LogH3 q11EdgeS005G016082P01LogH4_exact hBridge32
theorem q11EdgeS005G016082P01LogH2_exact : hsum (q11EdgeS005G016082P01LogY ^ 2) 2 4 = q11EdgeS005G016082P01LogH2 := by
  have hBridge1 : q11EdgeS005G016082P01LogY = N3.frac (41503927587) (591259741475) := by simp only [q11EdgeS005G016082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (591259741475 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (591259741475 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (349588081889083835175625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (41503927587 : Int) * (41503927587 : Int) * (349588081889083835175625 : Int) = (1722576005146939642569 : Int) * 591259741475 * 591259741475 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogY) = N3.frac (1722576005146939642569) (349588081889083835175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P01LogY ^ 2) = (q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogY) := pow_two q11EdgeS005G016082P01LogY
  have hBridge8 : (q11EdgeS005G016082P01LogY ^ 2) = N3.frac (1722576005146939642569) (349588081889083835175625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P01LogH2 = N3.frac (660271113454140093615771551027364465017586499325015517074552327831262688) (3289732460222060118427299729709030579857822675274865984716126747314453125) := by simp only [q11EdgeS005G016082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P01LogH3 = N3.frac (1349502955331004072827229573543974152359626308327) (9410310678914436473089919505482289999743748828125) := by simp only [q11EdgeS005G016082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (349588081889083835175625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9410310678914436473089919505482289999743748828125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3289732460222060118427299729709030579857822675274865984716126747314453125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1722576005146939642569 : Int) * (1349502955331004072827229573543974152359626308327 : Int) * (3289732460222060118427299729709030579857822675274865984716126747314453125 : Int) = (2324621409728069930311605085558349046021964270042320131326978368372063 : Int) * 349588081889083835175625 * 9410310678914436473089919505482289999743748828125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P01LogY ^ 2) * q11EdgeS005G016082P01LogH3) = N3.frac (2324621409728069930311605085558349046021964270042320131326978368372063) (3289732460222060118427299729709030579857822675274865984716126747314453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3289732460222060118427299729709030579857822675274865984716126747314453125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3289732460222060118427299729709030579857822675274865984716126747314453125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3289732460222060118427299729709030579857822675274865984716126747314453125 + (2324621409728069930311605085558349046021964270042320131326978368372063 : Int) * 5) * (3289732460222060118427299729709030579857822675274865984716126747314453125 : Int) = (660271113454140093615771551027364465017586499325015517074552327831262688 : Int) * 5 * 3289732460222060118427299729709030579857822675274865984716126747314453125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G016082P01LogY ^ 2) * q11EdgeS005G016082P01LogH3)) = N3.frac (660271113454140093615771551027364465017586499325015517074552327831262688) (3289732460222060118427299729709030579857822675274865984716126747314453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3289732460222060118427299729709030579857822675274865984716126747314453125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3289732460222060118427299729709030579857822675274865984716126747314453125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (660271113454140093615771551027364465017586499325015517074552327831262688 : Int) * 3289732460222060118427299729709030579857822675274865984716126747314453125 = (660271113454140093615771551027364465017586499325015517074552327831262688 : Int) * 3289732460222060118427299729709030579857822675274865984716126747314453125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G016082P01LogY ^ 2) * q11EdgeS005G016082P01LogH3)) = q11EdgeS005G016082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P01LogY ^ 2) 2 3 q11EdgeS005G016082P01LogH3 q11EdgeS005G016082P01LogH2 q11EdgeS005G016082P01LogH3_exact hBridge32
theorem q11EdgeS005G016082P01LogH1_exact : hsum (q11EdgeS005G016082P01LogY ^ 2) 1 5 = q11EdgeS005G016082P01LogH1 := by
  have hBridge1 : q11EdgeS005G016082P01LogY = N3.frac (41503927587) (591259741475) := by simp only [q11EdgeS005G016082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (591259741475 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (591259741475 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (349588081889083835175625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (41503927587 : Int) * (41503927587 : Int) * (349588081889083835175625 : Int) = (1722576005146939642569 : Int) * 591259741475 * 591259741475 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogY) = N3.frac (1722576005146939642569) (349588081889083835175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P01LogY ^ 2) = (q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogY) := pow_two q11EdgeS005G016082P01LogY
  have hBridge8 : (q11EdgeS005G016082P01LogY ^ 2) = N3.frac (1722576005146939642569) (349588081889083835175625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P01LogH1 = N3.frac (1153463362228070046287347581806267383854850567247972771071379163621680285639716262570791203574541) (3450153782091860349310817626617587428397329016970125344799861146482135794842148460899505615234375) := by simp only [q11EdgeS005G016082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P01LogH2 = N3.frac (660271113454140093615771551027364465017586499325015517074552327831262688) (3289732460222060118427299729709030579857822675274865984716126747314453125) := by simp only [q11EdgeS005G016082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (349588081889083835175625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3289732460222060118427299729709030579857822675274865984716126747314453125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1150051260697286783103605875539195809465776338990041781599953715494045264947382820299835205078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1722576005146939642569 : Int) * (660271113454140093615771551027364465017586499325015517074552327831262688 : Int) * (1150051260697286783103605875539195809465776338990041781599953715494045264947382820299835205078125 : Int) = (1137367176927754394580568755690524796358076085976996490475149375878340230777814090318666165472 : Int) * 349588081889083835175625 * 3289732460222060118427299729709030579857822675274865984716126747314453125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P01LogY ^ 2) * q11EdgeS005G016082P01LogH2) = N3.frac (1137367176927754394580568755690524796358076085976996490475149375878340230777814090318666165472) (1150051260697286783103605875539195809465776338990041781599953715494045264947382820299835205078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1150051260697286783103605875539195809465776338990041781599953715494045264947382820299835205078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3450153782091860349310817626617587428397329016970125344799861146482135794842148460899505615234375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1150051260697286783103605875539195809465776338990041781599953715494045264947382820299835205078125 + (1137367176927754394580568755690524796358076085976996490475149375878340230777814090318666165472 : Int) * 3) * (3450153782091860349310817626617587428397329016970125344799861146482135794842148460899505615234375 : Int) = (1153463362228070046287347581806267383854850567247972771071379163621680285639716262570791203574541 : Int) * 3 * 1150051260697286783103605875539195809465776338990041781599953715494045264947382820299835205078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G016082P01LogY ^ 2) * q11EdgeS005G016082P01LogH2)) = N3.frac (1153463362228070046287347581806267383854850567247972771071379163621680285639716262570791203574541) (3450153782091860349310817626617587428397329016970125344799861146482135794842148460899505615234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3450153782091860349310817626617587428397329016970125344799861146482135794842148460899505615234375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3450153782091860349310817626617587428397329016970125344799861146482135794842148460899505615234375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1153463362228070046287347581806267383854850567247972771071379163621680285639716262570791203574541 : Int) * 3450153782091860349310817626617587428397329016970125344799861146482135794842148460899505615234375 = (1153463362228070046287347581806267383854850567247972771071379163621680285639716262570791203574541 : Int) * 3450153782091860349310817626617587428397329016970125344799861146482135794842148460899505615234375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G016082P01LogY ^ 2) * q11EdgeS005G016082P01LogH2)) = q11EdgeS005G016082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P01LogY ^ 2) 1 4 q11EdgeS005G016082P01LogH2 q11EdgeS005G016082P01LogH1 q11EdgeS005G016082P01LogH2_exact hBridge32
theorem q11EdgeS005G016082P01LogH0_exact : hsum (q11EdgeS005G016082P01LogY ^ 2) 0 6 = q11EdgeS005G016082P01LogH0 := by
  have hBridge1 : q11EdgeS005G016082P01LogY = N3.frac (41503927587) (591259741475) := by simp only [q11EdgeS005G016082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (591259741475 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (591259741475 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (349588081889083835175625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (41503927587 : Int) * (41503927587 : Int) * (349588081889083835175625 : Int) = (1722576005146939642569 : Int) * 591259741475 * 591259741475 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogY) = N3.frac (1722576005146939642569) (349588081889083835175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P01LogY ^ 2) = (q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogY) := pow_two q11EdgeS005G016082P01LogY
  have hBridge8 : (q11EdgeS005G016082P01LogY ^ 2) = N3.frac (1722576005146939642569) (349588081889083835175625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P01LogH0 = N3.frac (402706523738150589352277746709125211714267460312330401046325352587456206945966336286847064125272383364821566624450115068) (402044214301287193921159062086600408749874070510067177298302272618628624187528681227639124701180615642154407501220703125) := by simp only [q11EdgeS005G016082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P01LogH1 = N3.frac (1153463362228070046287347581806267383854850567247972771071379163621680285639716262570791203574541) (3450153782091860349310817626617587428397329016970125344799861146482135794842148460899505615234375) := by simp only [q11EdgeS005G016082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (349588081889083835175625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3450153782091860349310817626617587428397329016970125344799861146482135794842148460899505615234375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (402044214301287193921159062086600408749874070510067177298302272618628624187528681227639124701180615642154407501220703125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1722576005146939642569 : Int) * (1153463362228070046287347581806267383854850567247972771071379163621680285639716262570791203574541 : Int) * (402044214301287193921159062086600408749874070510067177298302272618628624187528681227639124701180615642154407501220703125 : Int) = (662309436863395431118684622524802964393389802263223748023079968827582758437655059207939424091767722667159123229411943 : Int) * 349588081889083835175625 * 3450153782091860349310817626617587428397329016970125344799861146482135794842148460899505615234375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P01LogY ^ 2) * q11EdgeS005G016082P01LogH1) = N3.frac (662309436863395431118684622524802964393389802263223748023079968827582758437655059207939424091767722667159123229411943) (402044214301287193921159062086600408749874070510067177298302272618628624187528681227639124701180615642154407501220703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (402044214301287193921159062086600408749874070510067177298302272618628624187528681227639124701180615642154407501220703125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (402044214301287193921159062086600408749874070510067177298302272618628624187528681227639124701180615642154407501220703125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 402044214301287193921159062086600408749874070510067177298302272618628624187528681227639124701180615642154407501220703125 + (662309436863395431118684622524802964393389802263223748023079968827582758437655059207939424091767722667159123229411943 : Int) * 1) * (402044214301287193921159062086600408749874070510067177298302272618628624187528681227639124701180615642154407501220703125 : Int) = (402706523738150589352277746709125211714267460312330401046325352587456206945966336286847064125272383364821566624450115068 : Int) * 1 * 402044214301287193921159062086600408749874070510067177298302272618628624187528681227639124701180615642154407501220703125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G016082P01LogY ^ 2) * q11EdgeS005G016082P01LogH1)) = N3.frac (402706523738150589352277746709125211714267460312330401046325352587456206945966336286847064125272383364821566624450115068) (402044214301287193921159062086600408749874070510067177298302272618628624187528681227639124701180615642154407501220703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (402044214301287193921159062086600408749874070510067177298302272618628624187528681227639124701180615642154407501220703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (402044214301287193921159062086600408749874070510067177298302272618628624187528681227639124701180615642154407501220703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (402706523738150589352277746709125211714267460312330401046325352587456206945966336286847064125272383364821566624450115068 : Int) * 402044214301287193921159062086600408749874070510067177298302272618628624187528681227639124701180615642154407501220703125 = (402706523738150589352277746709125211714267460312330401046325352587456206945966336286847064125272383364821566624450115068 : Int) * 402044214301287193921159062086600408749874070510067177298302272618628624187528681227639124701180615642154407501220703125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G016082P01LogY ^ 2) * q11EdgeS005G016082P01LogH1)) = q11EdgeS005G016082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P01LogY ^ 2) 0 5 q11EdgeS005G016082P01LogH1 q11EdgeS005G016082P01LogH0 q11EdgeS005G016082P01LogH1_exact hBridge32
theorem q11EdgeS005G016082P01LogP0_exact : (q11EdgeS005G016082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G016082P01LogP0 := by
  have hBridge1 : q11EdgeS005G016082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G016082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G016082P01LogP1_exact : (q11EdgeS005G016082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G016082P01LogP1 := by
  have hBridge1 : q11EdgeS005G016082P01LogP1 = N3.frac (1722576005146939642569) (349588081889083835175625) := by simp only [q11EdgeS005G016082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P01LogY = N3.frac (41503927587) (591259741475) := by simp only [q11EdgeS005G016082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (591259741475 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (591259741475 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (349588081889083835175625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (41503927587 : Int) * (41503927587 : Int) * (349588081889083835175625 : Int) = (1722576005146939642569 : Int) * 591259741475 * 591259741475 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogY) = N3.frac (1722576005146939642569) (349588081889083835175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P01LogY ^ 2) = (q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogY) := pow_two q11EdgeS005G016082P01LogY
  have hBridge10 : (q11EdgeS005G016082P01LogY ^ 2) = N3.frac (1722576005146939642569) (349588081889083835175625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (349588081889083835175625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (349588081889083835175625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1722576005146939642569 : Int) * (349588081889083835175625 : Int) = (1722576005146939642569 : Int) * 1 * 349588081889083835175625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P01LogP0 * (q11EdgeS005G016082P01LogY ^ 2)) = N3.frac (1722576005146939642569) (349588081889083835175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (349588081889083835175625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (349588081889083835175625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1722576005146939642569 : Int) * 349588081889083835175625 = (1722576005146939642569 : Int) * 349588081889083835175625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P01LogP0 * (q11EdgeS005G016082P01LogY ^ 2)) = q11EdgeS005G016082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P01LogY ^ 2) 0 q11EdgeS005G016082P01LogP0 q11EdgeS005G016082P01LogP1 q11EdgeS005G016082P01LogP0_exact hBridge19
theorem q11EdgeS005G016082P01LogP2_exact : (q11EdgeS005G016082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G016082P01LogP2 := by
  have hBridge1 : q11EdgeS005G016082P01LogP2 = N3.frac (2967268093507989429966863172248305476919761) (122211826998888785364804149421847922074594140625) := by simp only [q11EdgeS005G016082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P01LogP1 = N3.frac (1722576005146939642569) (349588081889083835175625) := by simp only [q11EdgeS005G016082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P01LogY = N3.frac (41503927587) (591259741475) := by simp only [q11EdgeS005G016082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (591259741475 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (591259741475 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (349588081889083835175625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (41503927587 : Int) * (41503927587 : Int) * (349588081889083835175625 : Int) = (1722576005146939642569 : Int) * 591259741475 * 591259741475 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogY) = N3.frac (1722576005146939642569) (349588081889083835175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P01LogY ^ 2) = (q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogY) := pow_two q11EdgeS005G016082P01LogY
  have hBridge10 : (q11EdgeS005G016082P01LogY ^ 2) = N3.frac (1722576005146939642569) (349588081889083835175625) := hBridge9.trans hBridge8
  have hInt11 : (349588081889083835175625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (349588081889083835175625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (122211826998888785364804149421847922074594140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1722576005146939642569 : Int) * (1722576005146939642569 : Int) * (122211826998888785364804149421847922074594140625 : Int) = (2967268093507989429966863172248305476919761 : Int) * 349588081889083835175625 * 349588081889083835175625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P01LogP1 * (q11EdgeS005G016082P01LogY ^ 2)) = N3.frac (2967268093507989429966863172248305476919761) (122211826998888785364804149421847922074594140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (122211826998888785364804149421847922074594140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (122211826998888785364804149421847922074594140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2967268093507989429966863172248305476919761 : Int) * 122211826998888785364804149421847922074594140625 = (2967268093507989429966863172248305476919761 : Int) * 122211826998888785364804149421847922074594140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P01LogP1 * (q11EdgeS005G016082P01LogY ^ 2)) = q11EdgeS005G016082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P01LogY ^ 2) 1 q11EdgeS005G016082P01LogP1 q11EdgeS005G016082P01LogP2 q11EdgeS005G016082P01LogP1_exact hBridge19
theorem q11EdgeS005G016082P01LogP3_exact : (q11EdgeS005G016082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G016082P01LogP3 := by
  have hBridge1 : q11EdgeS005G016082P01LogP3 = N3.frac (5111344818714968180921008481818273848496357095829319760432906009) (42723798184702079460094801684532864673478216562011246554754892822265625) := by simp only [q11EdgeS005G016082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P01LogP2 = N3.frac (2967268093507989429966863172248305476919761) (122211826998888785364804149421847922074594140625) := by simp only [q11EdgeS005G016082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P01LogY = N3.frac (41503927587) (591259741475) := by simp only [q11EdgeS005G016082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (591259741475 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (591259741475 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (349588081889083835175625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (41503927587 : Int) * (41503927587 : Int) * (349588081889083835175625 : Int) = (1722576005146939642569 : Int) * 591259741475 * 591259741475 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogY) = N3.frac (1722576005146939642569) (349588081889083835175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P01LogY ^ 2) = (q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogY) := pow_two q11EdgeS005G016082P01LogY
  have hBridge10 : (q11EdgeS005G016082P01LogY ^ 2) = N3.frac (1722576005146939642569) (349588081889083835175625) := hBridge9.trans hBridge8
  have hInt11 : (122211826998888785364804149421847922074594140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (349588081889083835175625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (42723798184702079460094801684532864673478216562011246554754892822265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2967268093507989429966863172248305476919761 : Int) * (1722576005146939642569 : Int) * (42723798184702079460094801684532864673478216562011246554754892822265625 : Int) = (5111344818714968180921008481818273848496357095829319760432906009 : Int) * 122211826998888785364804149421847922074594140625 * 349588081889083835175625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P01LogP2 * (q11EdgeS005G016082P01LogY ^ 2)) = N3.frac (5111344818714968180921008481818273848496357095829319760432906009) (42723798184702079460094801684532864673478216562011246554754892822265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42723798184702079460094801684532864673478216562011246554754892822265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (42723798184702079460094801684532864673478216562011246554754892822265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5111344818714968180921008481818273848496357095829319760432906009 : Int) * 42723798184702079460094801684532864673478216562011246554754892822265625 = (5111344818714968180921008481818273848496357095829319760432906009 : Int) * 42723798184702079460094801684532864673478216562011246554754892822265625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P01LogP2 * (q11EdgeS005G016082P01LogY ^ 2)) = q11EdgeS005G016082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P01LogY ^ 2) 2 q11EdgeS005G016082P01LogP2 q11EdgeS005G016082P01LogP3 q11EdgeS005G016082P01LogP2_exact hBridge19
theorem q11EdgeS005G016082P01LogP4_exact : (q11EdgeS005G016082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G016082P01LogP4 := by
  have hBridge1 : q11EdgeS005G016082P01LogP4 = N3.frac (8804679938750538303501915537576378413480224557697686564553819429752133962668432297121) (14935730658406321858488387994015529993062030376494049111687710590831756687628348315582275390625) := by simp only [q11EdgeS005G016082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P01LogP3 = N3.frac (5111344818714968180921008481818273848496357095829319760432906009) (42723798184702079460094801684532864673478216562011246554754892822265625) := by simp only [q11EdgeS005G016082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P01LogY = N3.frac (41503927587) (591259741475) := by simp only [q11EdgeS005G016082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (591259741475 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (591259741475 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (349588081889083835175625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (41503927587 : Int) * (41503927587 : Int) * (349588081889083835175625 : Int) = (1722576005146939642569 : Int) * 591259741475 * 591259741475 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogY) = N3.frac (1722576005146939642569) (349588081889083835175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P01LogY ^ 2) = (q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogY) := pow_two q11EdgeS005G016082P01LogY
  have hBridge10 : (q11EdgeS005G016082P01LogY ^ 2) = N3.frac (1722576005146939642569) (349588081889083835175625) := hBridge9.trans hBridge8
  have hInt11 : (42723798184702079460094801684532864673478216562011246554754892822265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (349588081889083835175625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14935730658406321858488387994015529993062030376494049111687710590831756687628348315582275390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5111344818714968180921008481818273848496357095829319760432906009 : Int) * (1722576005146939642569 : Int) * (14935730658406321858488387994015529993062030376494049111687710590831756687628348315582275390625 : Int) = (8804679938750538303501915537576378413480224557697686564553819429752133962668432297121 : Int) * 42723798184702079460094801684532864673478216562011246554754892822265625 * 349588081889083835175625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P01LogP3 * (q11EdgeS005G016082P01LogY ^ 2)) = N3.frac (8804679938750538303501915537576378413480224557697686564553819429752133962668432297121) (14935730658406321858488387994015529993062030376494049111687710590831756687628348315582275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14935730658406321858488387994015529993062030376494049111687710590831756687628348315582275390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (14935730658406321858488387994015529993062030376494049111687710590831756687628348315582275390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8804679938750538303501915537576378413480224557697686564553819429752133962668432297121 : Int) * 14935730658406321858488387994015529993062030376494049111687710590831756687628348315582275390625 = (8804679938750538303501915537576378413480224557697686564553819429752133962668432297121 : Int) * 14935730658406321858488387994015529993062030376494049111687710590831756687628348315582275390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P01LogP3 * (q11EdgeS005G016082P01LogY ^ 2)) = q11EdgeS005G016082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P01LogY ^ 2) 3 q11EdgeS005G016082P01LogP3 q11EdgeS005G016082P01LogP4 q11EdgeS005G016082P01LogP3_exact hBridge19
theorem q11EdgeS005G016082P01LogP5_exact : (q11EdgeS005G016082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G016082P01LogP5 := by
  have hBridge1 : q11EdgeS005G016082P01LogP5 = N3.frac (15166730395490303485580256087338660419959303897716044407969247062147540833609753214727170212803535347743849) (5221353432484249271703364442683122191556806110520352951926003540501670443993878976982326294820527475872135162353515625) := by simp only [q11EdgeS005G016082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P01LogP4 = N3.frac (8804679938750538303501915537576378413480224557697686564553819429752133962668432297121) (14935730658406321858488387994015529993062030376494049111687710590831756687628348315582275390625) := by simp only [q11EdgeS005G016082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P01LogY = N3.frac (41503927587) (591259741475) := by simp only [q11EdgeS005G016082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (591259741475 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (591259741475 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (349588081889083835175625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (41503927587 : Int) * (41503927587 : Int) * (349588081889083835175625 : Int) = (1722576005146939642569 : Int) * 591259741475 * 591259741475 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogY) = N3.frac (1722576005146939642569) (349588081889083835175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P01LogY ^ 2) = (q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogY) := pow_two q11EdgeS005G016082P01LogY
  have hBridge10 : (q11EdgeS005G016082P01LogY ^ 2) = N3.frac (1722576005146939642569) (349588081889083835175625) := hBridge9.trans hBridge8
  have hInt11 : (14935730658406321858488387994015529993062030376494049111687710590831756687628348315582275390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (349588081889083835175625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5221353432484249271703364442683122191556806110520352951926003540501670443993878976982326294820527475872135162353515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8804679938750538303501915537576378413480224557697686564553819429752133962668432297121 : Int) * (1722576005146939642569 : Int) * (5221353432484249271703364442683122191556806110520352951926003540501670443993878976982326294820527475872135162353515625 : Int) = (15166730395490303485580256087338660419959303897716044407969247062147540833609753214727170212803535347743849 : Int) * 14935730658406321858488387994015529993062030376494049111687710590831756687628348315582275390625 * 349588081889083835175625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P01LogP4 * (q11EdgeS005G016082P01LogY ^ 2)) = N3.frac (15166730395490303485580256087338660419959303897716044407969247062147540833609753214727170212803535347743849) (5221353432484249271703364442683122191556806110520352951926003540501670443993878976982326294820527475872135162353515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5221353432484249271703364442683122191556806110520352951926003540501670443993878976982326294820527475872135162353515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5221353432484249271703364442683122191556806110520352951926003540501670443993878976982326294820527475872135162353515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15166730395490303485580256087338660419959303897716044407969247062147540833609753214727170212803535347743849 : Int) * 5221353432484249271703364442683122191556806110520352951926003540501670443993878976982326294820527475872135162353515625 = (15166730395490303485580256087338660419959303897716044407969247062147540833609753214727170212803535347743849 : Int) * 5221353432484249271703364442683122191556806110520352951926003540501670443993878976982326294820527475872135162353515625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P01LogP4 * (q11EdgeS005G016082P01LogY ^ 2)) = q11EdgeS005G016082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P01LogY ^ 2) 4 q11EdgeS005G016082P01LogP4 q11EdgeS005G016082P01LogP5 q11EdgeS005G016082P01LogP4_exact hBridge19
theorem q11EdgeS005G016082P01LogP6_exact : (q11EdgeS005G016082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G016082P01LogP6 := by
  have hBridge1 : q11EdgeS005G016082P01LogP6 = N3.frac (26125845855804350937682145841481258423302149179272719948938699867935629988189871401293585469530422867115060325160283292628308081) (1825322931327152700180936892923257697481109598755037231891530152935263599005045481362331129429896824450809793278912008680920660495758056640625) := by simp only [q11EdgeS005G016082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P01LogP5 = N3.frac (15166730395490303485580256087338660419959303897716044407969247062147540833609753214727170212803535347743849) (5221353432484249271703364442683122191556806110520352951926003540501670443993878976982326294820527475872135162353515625) := by simp only [q11EdgeS005G016082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P01LogY = N3.frac (41503927587) (591259741475) := by simp only [q11EdgeS005G016082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (591259741475 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (591259741475 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (349588081889083835175625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (41503927587 : Int) * (41503927587 : Int) * (349588081889083835175625 : Int) = (1722576005146939642569 : Int) * 591259741475 * 591259741475 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogY) = N3.frac (1722576005146939642569) (349588081889083835175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P01LogY ^ 2) = (q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogY) := pow_two q11EdgeS005G016082P01LogY
  have hBridge10 : (q11EdgeS005G016082P01LogY ^ 2) = N3.frac (1722576005146939642569) (349588081889083835175625) := hBridge9.trans hBridge8
  have hInt11 : (5221353432484249271703364442683122191556806110520352951926003540501670443993878976982326294820527475872135162353515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (349588081889083835175625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1825322931327152700180936892923257697481109598755037231891530152935263599005045481362331129429896824450809793278912008680920660495758056640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15166730395490303485580256087338660419959303897716044407969247062147540833609753214727170212803535347743849 : Int) * (1722576005146939642569 : Int) * (1825322931327152700180936892923257697481109598755037231891530152935263599005045481362331129429896824450809793278912008680920660495758056640625 : Int) = (26125845855804350937682145841481258423302149179272719948938699867935629988189871401293585469530422867115060325160283292628308081 : Int) * 5221353432484249271703364442683122191556806110520352951926003540501670443993878976982326294820527475872135162353515625 * 349588081889083835175625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P01LogP5 * (q11EdgeS005G016082P01LogY ^ 2)) = N3.frac (26125845855804350937682145841481258423302149179272719948938699867935629988189871401293585469530422867115060325160283292628308081) (1825322931327152700180936892923257697481109598755037231891530152935263599005045481362331129429896824450809793278912008680920660495758056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1825322931327152700180936892923257697481109598755037231891530152935263599005045481362331129429896824450809793278912008680920660495758056640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1825322931327152700180936892923257697481109598755037231891530152935263599005045481362331129429896824450809793278912008680920660495758056640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (26125845855804350937682145841481258423302149179272719948938699867935629988189871401293585469530422867115060325160283292628308081 : Int) * 1825322931327152700180936892923257697481109598755037231891530152935263599005045481362331129429896824450809793278912008680920660495758056640625 = (26125845855804350937682145841481258423302149179272719948938699867935629988189871401293585469530422867115060325160283292628308081 : Int) * 1825322931327152700180936892923257697481109598755037231891530152935263599005045481362331129429896824450809793278912008680920660495758056640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P01LogP5 * (q11EdgeS005G016082P01LogY ^ 2)) = q11EdgeS005G016082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P01LogY ^ 2) 5 q11EdgeS005G016082P01LogP5 q11EdgeS005G016082P01LogP6 q11EdgeS005G016082P01LogP5_exact hBridge19
def q11EdgeS005G016082P01LogPositive : QI := ⟨((154616400351 : Rat) / 1099511627776), ((154616400353 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G016082P01LogPositive_exact : logPos q11EdgeS005G016082P01LogArgument q11EdgeS005G016082P01LogK = q11EdgeS005G016082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G016082P01LogArgument q11EdgeS005G016082P01LogK q11EdgeS005G016082P01LogDown q11EdgeS005G016082P01LogUp q11EdgeS005G016082P01LogY q11EdgeS005G016082P01LogH0 q11EdgeS005G016082P01LogP6 q11EdgeS005G016082P01LogPositive
    q11EdgeS005G016082P01LogDown_exact q11EdgeS005G016082P01LogUp_exact q11EdgeS005G016082P01LogY_exact q11EdgeS005G016082P01LogH0_exact q11EdgeS005G016082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P01LogDown = N3.frac (316381834531) (274877906944) := by simp only [q11EdgeS005G016082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G016082P01LogUp = N3.frac (1265527338125) (1099511627776) := by simp only [q11EdgeS005G016082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G016082P01LogY = N3.frac (41503927587) (591259741475) := by simp only [q11EdgeS005G016082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G016082P01LogH0 = N3.frac (402706523738150589352277746709125211714267460312330401046325352587456206945966336286847064125272383364821566624450115068) (402044214301287193921159062086600408749874070510067177298302272618628624187528681227639124701180615642154407501220703125) := by simp only [q11EdgeS005G016082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G016082P01LogP6 = N3.frac (26125845855804350937682145841481258423302149179272719948938699867935629988189871401293585469530422867115060325160283292628308081) (1825322931327152700180936892923257697481109598755037231891530152935263599005045481362331129429896824450809793278912008680920660495758056640625) := by simp only [q11EdgeS005G016082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (316381834531 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G016082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (591259741475 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 591259741475 ≤ (41503927587 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G016082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (591259741475 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (402044214301287193921159062086600408749874070510067177298302272618628624187528681227639124701180615642154407501220703125 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (237712558209298564037552698581676831739079870868588240634277190664895331606153139981801594495415337431861556091203553676605224609375 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (41503927587 : Int) * (402706523738150589352277746709125211714267460312330401046325352587456206945966336286847064125272383364821566624450115068 : Int) * (237712558209298564037552698581676831739079870868588240634277190664895331606153139981801594495415337431861556091203553676605224609375 : Int) = (16713902400040698609778308832927060339105000807553357368245356466232025497619073242988991009998850495824457704357073599476089580916 : Int) * 591259741475 * 402044214301287193921159062086600408749874070510067177298302272618628624187528681227639124701180615642154407501220703125 := by decide +kernel
  have hBridge21 : (q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogH0) = N3.frac (16713902400040698609778308832927060339105000807553357368245356466232025497619073242988991009998850495824457704357073599476089580916) (237712558209298564037552698581676831739079870868588240634277190664895331606153139981801594495415337431861556091203553676605224609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (237712558209298564037552698581676831739079870868588240634277190664895331606153139981801594495415337431861556091203553676605224609375 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (237712558209298564037552698581676831739079870868588240634277190664895331606153139981801594495415337431861556091203553676605224609375 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (16713902400040698609778308832927060339105000807553357368245356466232025497619073242988991009998850495824457704357073599476089580916 : Int) * (237712558209298564037552698581676831739079870868588240634277190664895331606153139981801594495415337431861556091203553676605224609375 : Int) = (33427804800081397219556617665854120678210001615106714736490712932464050995238146485977982019997700991648915408714147198952179161832 : Int) * 1 * 237712558209298564037552698581676831739079870868588240634277190664895331606153139981801594495415337431861556091203553676605224609375 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogH0)) = N3.frac (33427804800081397219556617665854120678210001615106714736490712932464050995238146485977982019997700991648915408714147198952179161832) (237712558209298564037552698581676831739079870868588240634277190664895331606153139981801594495415337431861556091203553676605224609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (591259741475 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1825322931327152700180936892923257697481109598755037231891530152935263599005045481362331129429896824450809793278912008680920660495758056640625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1079239964484881484156828933033095103227484620056044295582185743466671167958701258530908834390065560560709257228487706821954105489708153903484344482421875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (41503927587 : Int) * (26125845855804350937682145841481258423302149179272719948938699867935629988189871401293585469530422867115060325160283292628308081 : Int) * (1079239964484881484156828933033095103227484620056044295582185743466671167958701258530908834390065560560709257228487706821954105489708153903484344482421875 : Int) = (1084325214548427824957095330627611330418366192958006450085282136820726850207058087846131189454986065570232387332589071945651229500150930547 : Int) * 591259741475 * 1825322931327152700180936892923257697481109598755037231891530152935263599005045481362331129429896824450809793278912008680920660495758056640625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogP6) = N3.frac (1084325214548427824957095330627611330418366192958006450085282136820726850207058087846131189454986065570232387332589071945651229500150930547) (1079239964484881484156828933033095103227484620056044295582185743466671167958701258530908834390065560560709257228487706821954105489708153903484344482421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (591259741475 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (591259741475 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (349588081889083835175625 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (41503927587 : Int) * (41503927587 : Int) * (349588081889083835175625 : Int) = (1722576005146939642569 : Int) * 591259741475 * 591259741475 := by decide +kernel
  have hBridge36 : (q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogY) = N3.frac (1722576005146939642569) (349588081889083835175625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G016082P01LogY ^ 2) = (q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogY) := pow_two q11EdgeS005G016082P01LogY
  have hBridge38 : (q11EdgeS005G016082P01LogY ^ 2) = N3.frac (1722576005146939642569) (349588081889083835175625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (349588081889083835175625 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (349588081889083835175625 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 349588081889083835175625 - (1722576005146939642569 : Int) * 1) * (349588081889083835175625 : Int) = (347865505883936895533056 : Int) * 1 * 349588081889083835175625 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G016082P01LogY ^ 2)) = N3.frac (347865505883936895533056) (349588081889083835175625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1079239964484881484156828933033095103227484620056044295582185743466671167958701258530908834390065560560709257228487706821954105489708153903484344482421875 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (349588081889083835175625 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1073922069044707031265536970238397999408767030533380173992105939560091999824840911871557374202811722999294534545421380892364712181760000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (347865505883936895533056 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1084325214548427824957095330627611330418366192958006450085282136820726850207058087846131189454986065570232387332589071945651229500150930547 : Int) * 349588081889083835175625 * (1073922069044707031265536970238397999408767030533380173992105939560091999824840911871557374202811722999294534545421380892364712181760000000000000000000000 : Int) = (1084325214548427824957095330627611330418366192958006450085282136820726850207058087846131189454986065570232387332589071945651229500150930547 : Int) * 1079239964484881484156828933033095103227484620056044295582185743466671167958701258530908834390065560560709257228487706821954105489708153903484344482421875 * (347865505883936895533056 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogP6) / ((1 : Rat) - (q11EdgeS005G016082P01LogY ^ 2))) = N3.frac (1084325214548427824957095330627611330418366192958006450085282136820726850207058087846131189454986065570232387332589071945651229500150930547) (1073922069044707031265536970238397999408767030533380173992105939560091999824840911871557374202811722999294534545421380892364712181760000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1073922069044707031265536970238397999408767030533380173992105939560091999824840911871557374202811722999294534545421380892364712181760000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (536961034522353515632768485119198999704383515266690086996052969780045999912420455935778687101405861499647267272710690446182356090880000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (1084325214548427824957095330627611330418366192958006450085282136820726850207058087846131189454986065570232387332589071945651229500150930547 : Int) * (536961034522353515632768485119198999704383515266690086996052969780045999912420455935778687101405861499647267272710690446182356090880000000000000000000000 : Int) = (1084325214548427824957095330627611330418366192958006450085282136820726850207058087846131189454986065570232387332589071945651229500150930547 : Int) * 1 * 1073922069044707031265536970238397999408767030533380173992105939560091999824840911871557374202811722999294534545421380892364712181760000000000000000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogP6) / ((1 : Rat) - (q11EdgeS005G016082P01LogY ^ 2)))) = N3.frac (1084325214548427824957095330627611330418366192958006450085282136820726850207058087846131189454986065570232387332589071945651229500150930547) (536961034522353515632768485119198999704383515266690086996052969780045999912420455935778687101405861499647267272710690446182356090880000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G016082P01LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G016082P01LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G016082P01LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G016082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1265527338125 : Int) * 274877906944 - (316381834531 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge70 : (q11EdgeS005G016082P01LogUp - q11EdgeS005G016082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1265527338124 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (316381834531 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 274877906944 * (1265527338124 : Int) = (1 : Int) * 1099511627776 * (316381834531 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G016082P01LogUp - q11EdgeS005G016082P01LogDown) / q11EdgeS005G016082P01LogDown) = N3.frac (1) (1265527338124) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (237712558209298564037552698581676831739079870868588240634277190664895331606153139981801594495415337431861556091203553676605224609375 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (536961034522353515632768485119198999704383515266690086996052969780045999912420455935778687101405861499647267272710690446182356090880000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (5906571379745888671960453336311188996748218667933590956956582667580505999036625015293565558115464476496119939999817594908005916999680000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((33427804800081397219556617665854120678210001615106714736490712932464050995238146485977982019997700991648915408714147198952179161832 : Int) * 536961034522353515632768485119198999704383515266690086996052969780045999912420455935778687101405861499647267272710690446182356090880000000000000000000000 - (1084325214548427824957095330627611330418366192958006450085282136820726850207058087846131189454986065570232387332589071945651229500150930547 : Int) * 237712558209298564037552698581676831739079870868588240634277190664895331606153139981801594495415337431861556091203553676605224609375) * (5906571379745888671960453336311188996748218667933590956956582667580505999036625015293565558115464476496119939999817594908005916999680000000000000000000000 : Int) = (830598587669260164162325438826280051850054242677628975725206670559642412627757959960985600357863994889132112774927722608644966141882194710627884549015311 : Int) * 237712558209298564037552698581676831739079870868588240634277190664895331606153139981801594495415337431861556091203553676605224609375 * 536961034522353515632768485119198999704383515266690086996052969780045999912420455935778687101405861499647267272710690446182356090880000000000000000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogP6) / ((1 : Rat) - (q11EdgeS005G016082P01LogY ^ 2))))) = N3.frac (830598587669260164162325438826280051850054242677628975725206670559642412627757959960985600357863994889132112774927722608644966141882194710627884549015311) (5906571379745888671960453336311188996748218667933590956956582667580505999036625015293565558115464476496119939999817594908005916999680000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G016082P01LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5906571379745888671960453336311188996748218667933590956956582667580505999036625015293565558115464476496119939999817594908005916999680000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (5906571379745888671960453336311188996748218667933590956956582667580505999036625015293565558115464476496119939999817594908005916999680000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((830598587669260164162325438826280051850054242677628975725206670559642412627757959960985600357863994889132112774927722608644966141882194710627884549015311 : Int) * 1 + (0 : Int) * 5906571379745888671960453336311188996748218667933590956956582667580505999036625015293565558115464476496119939999817594908005916999680000000000000000000000) * (5906571379745888671960453336311188996748218667933590956956582667580505999036625015293565558115464476496119939999817594908005916999680000000000000000000000 : Int) = (830598587669260164162325438826280051850054242677628975725206670559642412627757959960985600357863994889132112774927722608644966141882194710627884549015311 : Int) * 5906571379745888671960453336311188996748218667933590956956582667580505999036625015293565558115464476496119939999817594908005916999680000000000000000000000 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogP6) / ((1 : Rat) - (q11EdgeS005G016082P01LogY ^ 2))))) + ((q11EdgeS005G016082P01LogK : Rat) * L2.lo)) = N3.frac (830598587669260164162325438826280051850054242677628975725206670559642412627757959960985600357863994889132112774927722608644966141882194710627884549015311) (5906571379745888671960453336311188996748218667933590956956582667580505999036625015293565558115464476496119939999817594908005916999680000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (237712558209298564037552698581676831739079870868588240634277190664895331606153139981801594495415337431861556091203553676605224609375 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (536961034522353515632768485119198999704383515266690086996052969780045999912420455935778687101405861499647267272710690446182356090880000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1181314275949177734392090667262237799349643733586718191391316533516101199807325003058713111623092895299223987999963518981601183399936000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((33427804800081397219556617665854120678210001615106714736490712932464050995238146485977982019997700991648915408714147198952179161832 : Int) * 536961034522353515632768485119198999704383515266690086996052969780045999912420455935778687101405861499647267272710690446182356090880000000000000000000000 + (1084325214548427824957095330627611330418366192958006450085282136820726850207058087846131189454986065570232387332589071945651229500150930547 : Int) * 237712558209298564037552698581676831739079870868588240634277190664895331606153139981801594495415337431861556091203553676605224609375) * (1181314275949177734392090667262237799349643733586718191391316533516101199807325003058713111623092895299223987999963518981601183399936000000000000000000000 : Int) = (166119717533856803863409100847685821589465610025379635956290349340308857766953603190338031127159321955060024493674053544233256620292999807535377573897469 : Int) * 237712558209298564037552698581676831739079870868588240634277190664895331606153139981801594495415337431861556091203553676605224609375 * 536961034522353515632768485119198999704383515266690086996052969780045999912420455935778687101405861499647267272710690446182356090880000000000000000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogP6) / ((1 : Rat) - (q11EdgeS005G016082P01LogY ^ 2))))) = N3.frac (166119717533856803863409100847685821589465610025379635956290349340308857766953603190338031127159321955060024493674053544233256620292999807535377573897469) (1181314275949177734392090667262237799349643733586718191391316533516101199807325003058713111623092895299223987999963518981601183399936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1181314275949177734392090667262237799349643733586718191391316533516101199807325003058713111623092895299223987999963518981601183399936000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1265527338124 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1181314275949177734392090667262237799349643733586718191391316533516101199807325003058713111623092895299223987999963518981601183399936000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((166119717533856803863409100847685821589465610025379635956290349340308857766953603190338031127159321955060024493674053544233256620292999807535377573897469 : Int) * 1265527338124 + (1 : Int) * 1181314275949177734392090667262237799349643733586718191391316533516101199807325003058713111623092895299223987999963518981601183399936000000000000000000000) * (1181314275949177734392090667262237799349643733586718191391316533516101199807325003058713111623092895299223987999963518981601183399936000000000000000000000 : Int) = (166119717534790260012764468761414782098068899238783286562473196981190593840557700968177119482441194305705475918777276412175097860356999807535377573897469 : Int) * 1181314275949177734392090667262237799349643733586718191391316533516101199807325003058713111623092895299223987999963518981601183399936000000000000000000000 * 1265527338124 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogP6) / ((1 : Rat) - (q11EdgeS005G016082P01LogY ^ 2))))) + ((q11EdgeS005G016082P01LogUp - q11EdgeS005G016082P01LogDown) / q11EdgeS005G016082P01LogDown)) = N3.frac (166119717534790260012764468761414782098068899238783286562473196981190593840557700968177119482441194305705475918777276412175097860356999807535377573897469) (1181314275949177734392090667262237799349643733586718191391316533516101199807325003058713111623092895299223987999963518981601183399936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G016082P01LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1181314275949177734392090667262237799349643733586718191391316533516101199807325003058713111623092895299223987999963518981601183399936000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1181314275949177734392090667262237799349643733586718191391316533516101199807325003058713111623092895299223987999963518981601183399936000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((166119717534790260012764468761414782098068899238783286562473196981190593840557700968177119482441194305705475918777276412175097860356999807535377573897469 : Int) * 1 + (0 : Int) * 1181314275949177734392090667262237799349643733586718191391316533516101199807325003058713111623092895299223987999963518981601183399936000000000000000000000) * (1181314275949177734392090667262237799349643733586718191391316533516101199807325003058713111623092895299223987999963518981601183399936000000000000000000000 : Int) = (166119717534790260012764468761414782098068899238783286562473196981190593840557700968177119482441194305705475918777276412175097860356999807535377573897469 : Int) * 1181314275949177734392090667262237799349643733586718191391316533516101199807325003058713111623092895299223987999963518981601183399936000000000000000000000 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogP6) / ((1 : Rat) - (q11EdgeS005G016082P01LogY ^ 2))))) + ((q11EdgeS005G016082P01LogUp - q11EdgeS005G016082P01LogDown) / q11EdgeS005G016082P01LogDown)) + ((q11EdgeS005G016082P01LogK : Rat) * L2.hi)) = N3.frac (166119717534790260012764468761414782098068899238783286562473196981190593840557700968177119482441194305705475918777276412175097860356999807535377573897469) (1181314275949177734392090667262237799349643733586718191391316533516101199807325003058713111623092895299223987999963518981601183399936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (5906571379745888671960453336311188996748218667933590956956582667580505999036625015293565558115464476496119939999817594908005916999680000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (154616400351 : Int) * 5906571379745888671960453336311188996748218667933590956956582667580505999036625015293565558115464476496119939999817594908005916999680000000000000000000000 ≤ (830598587669260164162325438826280051850054242677628975725206670559642412627757959960985600357863994889132112774927722608644966141882194710627884549015311 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (830598587669260164162325438826280051850054242677628975725206670559642412627757959960985600357863994889132112774927722608644966141882194710627884549015311 : Int) * 1099511627776 < ((154616400351 : Int)+1) * 5906571379745888671960453336311188996748218667933590956956582667580505999036625015293565558115464476496119939999817594908005916999680000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogP6) / ((1 : Rat) - (q11EdgeS005G016082P01LogY ^ 2))))) + ((q11EdgeS005G016082P01LogK : Rat) * L2.lo))) = N3.frac (154616400351) 1099511627776 := root129_rdn_cert (154616400351 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1181314275949177734392090667262237799349643733586718191391316533516101199807325003058713111623092895299223987999963518981601183399936000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((154616400353 : Int)-1) * 1181314275949177734392090667262237799349643733586718191391316533516101199807325003058713111623092895299223987999963518981601183399936000000000000000000000 < (166119717534790260012764468761414782098068899238783286562473196981190593840557700968177119482441194305705475918777276412175097860356999807535377573897469 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (166119717534790260012764468761414782098068899238783286562473196981190593840557700968177119482441194305705475918777276412175097860356999807535377573897469 : Int) * 1099511627776 ≤ (154616400353 : Int) * 1181314275949177734392090667262237799349643733586718191391316533516101199807325003058713111623092895299223987999963518981601183399936000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogP6) / ((1 : Rat) - (q11EdgeS005G016082P01LogY ^ 2))))) + ((q11EdgeS005G016082P01LogUp - q11EdgeS005G016082P01LogDown) / q11EdgeS005G016082P01LogDown)) + ((q11EdgeS005G016082P01LogK : Rat) * L2.hi))) = N3.frac (154616400353) 1099511627776 := root129_rup_cert (154616400353 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G016082P01LogPositive.lo = N3.frac (154616400351) (1099511627776) := by simp only [q11EdgeS005G016082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G016082P01LogPositive.hi = N3.frac (154616400353) (1099511627776) := by simp only [q11EdgeS005G016082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (154616400351 : Int) * 1099511627776 = (154616400351 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogP6) / ((1 : Rat) - (q11EdgeS005G016082P01LogY ^ 2))))) + ((q11EdgeS005G016082P01LogK : Rat) * L2.lo))) = q11EdgeS005G016082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (154616400353 : Int) * 1099511627776 = (154616400353 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082P01LogY * q11EdgeS005G016082P01LogP6) / ((1 : Rat) - (q11EdgeS005G016082P01LogY ^ 2))))) + ((q11EdgeS005G016082P01LogUp - q11EdgeS005G016082P01LogDown) / q11EdgeS005G016082P01LogDown)) + ((q11EdgeS005G016082P01LogK : Rat) * L2.hi))) = q11EdgeS005G016082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G016082P01LogValue : QI := ⟨((154616400351 : Rat) / 1099511627776), ((154616400353 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G016082P01LogValue_exact : logI q11EdgeS005G016082P01LogArgument = q11EdgeS005G016082P01LogValue := by
  refine q11LogI082_exact q11EdgeS005G016082P01LogArgument q11EdgeS005G016082P01LogK q11EdgeS005G016082P01LogPositive q11EdgeS005G016082P01LogValue q11EdgeS005G016082P01LogK_exact q11EdgeS005G016082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P01LogArgument = N3.frac (8134486203933518814761568705477270251329) (7067379658871366388646303622184006250000) := by simp only [q11EdgeS005G016082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (7067379658871366388646303622184006250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 7067379658871366388646303622184006250000 < (8134486203933518814761568705477270251329 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G016082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082P01LogPositive.lo = N3.frac (154616400351) (1099511627776) := by simp only [q11EdgeS005G016082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G016082P01LogPositive.hi = N3.frac (154616400353) (1099511627776) := by simp only [q11EdgeS005G016082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G016082P01LogValue.lo = N3.frac (154616400351) (1099511627776) := by simp only [q11EdgeS005G016082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G016082P01LogValue.hi = N3.frac (154616400353) (1099511627776) := by simp only [q11EdgeS005G016082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (154616400351 : Int) * 1099511627776 = (154616400351 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G016082P01LogPositive.lo = q11EdgeS005G016082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (154616400353 : Int) * 1099511627776 = (154616400353 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G016082P01LogPositive.hi = q11EdgeS005G016082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G016082P01AtanMagnitude : Rat := ((19762639350766648927 : Rat) / 87999569827500000000)
def q11EdgeS005G016082P01AtanReduced : Rat := ((19762639350766648927 : Rat) / 87999569827500000000)
def q11EdgeS005G016082P01AtanRatio : Rat := ((-8949012424433404292 : Rat) / 371760918660766648927)
def q11EdgeS005G016082P01AtanDown : Rat := ((-6616848843 : Rat) / 274877906944)
def q11EdgeS005G016082P01AtanUp : Rat := ((-26467395371 : Rat) / 1099511627776)
def q11EdgeS005G016082P01AtanIndex : Nat := 1
theorem q11EdgeS005G016082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G016082P01AtanArgument = q11EdgeS005G016082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G016082P01AtanArgument = N3.frac (19762639350766648927) (87999569827500000000) := by simp only [q11EdgeS005G016082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (87999569827500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 87999569827500000000 ≤ (19762639350766648927 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G016082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G016082P01AtanMagnitude = N3.frac (19762639350766648927) (87999569827500000000) := by simp only [q11EdgeS005G016082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (87999569827500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (87999569827500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (19762639350766648927 : Int) * 87999569827500000000 = (19762639350766648927 : Int) * 87999569827500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G016082P01AtanArgument = q11EdgeS005G016082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G016082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G016082P01AtanMagnitude = q11EdgeS005G016082P01AtanReduced := by
  have hBridge1 : q11EdgeS005G016082P01AtanMagnitude = N3.frac (19762639350766648927) (87999569827500000000) := by simp only [q11EdgeS005G016082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (87999569827500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (19762639350766648927 : Int) * 1 ≤ (1 : Int) * 87999569827500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G016082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G016082P01AtanReduced = N3.frac (19762639350766648927) (87999569827500000000) := by simp only [q11EdgeS005G016082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (87999569827500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (87999569827500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (19762639350766648927 : Int) * 87999569827500000000 = (19762639350766648927 : Int) * 87999569827500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G016082P01AtanMagnitude = q11EdgeS005G016082P01AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G016082P01AtanIndex_exact : atIdx q11EdgeS005G016082P01AtanReduced = q11EdgeS005G016082P01AtanIndex := by
  have hBridge1 : q11EdgeS005G016082P01AtanReduced = N3.frac (19762639350766648927) (87999569827500000000) := by simp only [q11EdgeS005G016082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (87999569827500000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 87999569827500000000 ≤ (19762639350766648927 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G016082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (87999569827500000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (19762639350766648927 : Int) * 8 < (3 : Int) * 87999569827500000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G016082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G016082P01AtanIndex]
theorem q11EdgeS005G016082P01AtanRatio_exact : (q11EdgeS005G016082P01AtanReduced - (q11EdgeS005G016082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G016082P01AtanReduced * ((q11EdgeS005G016082P01AtanIndex : Rat) / 4)) = q11EdgeS005G016082P01AtanRatio := by
  have hBridge1 : q11EdgeS005G016082P01AtanReduced = N3.frac (19762639350766648927) (87999569827500000000) := by simp only [q11EdgeS005G016082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G016082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G016082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G016082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G016082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (87999569827500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (87999569827500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((19762639350766648927 : Int) * 4 - (1 : Int) * 87999569827500000000) * (87999569827500000000 : Int) = (-2237253106108351073 : Int) * 87999569827500000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G016082P01AtanReduced - ((q11EdgeS005G016082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2237253106108351073) (87999569827500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (87999569827500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (351998279310000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (19762639350766648927 : Int) * (1 : Int) * (351998279310000000000 : Int) = (19762639350766648927 : Int) * 87999569827500000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G016082P01AtanReduced * ((q11EdgeS005G016082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (19762639350766648927) (351998279310000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (351998279310000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (351998279310000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 351998279310000000000 + (19762639350766648927 : Int) * 1) * (351998279310000000000 : Int) = (371760918660766648927 : Int) * 1 * 351998279310000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G016082P01AtanReduced * ((q11EdgeS005G016082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (371760918660766648927) (351998279310000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (87999569827500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (351998279310000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (371760918660766648927 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (371760918660766648927 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-2237253106108351073 : Int) * 351998279310000000000 * (371760918660766648927 : Int) = (-8949012424433404292 : Int) * 87999569827500000000 * (371760918660766648927 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G016082P01AtanReduced - ((q11EdgeS005G016082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G016082P01AtanReduced * ((q11EdgeS005G016082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-8949012424433404292) (371760918660766648927) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G016082P01AtanRatio = N3.frac (-8949012424433404292) (371760918660766648927) := by simp only [q11EdgeS005G016082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (371760918660766648927 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (371760918660766648927 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-8949012424433404292 : Int) * 371760918660766648927 = (-8949012424433404292 : Int) * 371760918660766648927 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G016082P01AtanReduced - ((q11EdgeS005G016082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G016082P01AtanReduced * ((q11EdgeS005G016082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G016082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G016082P01AtanDown_exact : rdn q11EdgeS005G016082P01AtanRatio = q11EdgeS005G016082P01AtanDown := by
  have hBridge1 : q11EdgeS005G016082P01AtanRatio = N3.frac (-8949012424433404292) (371760918660766648927) := by simp only [q11EdgeS005G016082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (371760918660766648927 : Nat) := by decide +kernel
  have hInt3 : (-26467395372 : Int) * 371760918660766648927 ≤ (-8949012424433404292 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-8949012424433404292 : Int) * 1099511627776 < ((-26467395372 : Int)+1) * 371760918660766648927 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G016082P01AtanRatio) = N3.frac (-26467395372) 1099511627776 := root129_rdn_cert (-26467395372 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G016082P01AtanDown = N3.frac (-6616848843) (274877906944) := by simp only [q11EdgeS005G016082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-26467395372 : Int) * 274877906944 = (-6616848843 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G016082P01AtanRatio) = q11EdgeS005G016082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G016082P01AtanUp_exact : rup q11EdgeS005G016082P01AtanRatio = q11EdgeS005G016082P01AtanUp := by
  have hBridge1 : q11EdgeS005G016082P01AtanRatio = N3.frac (-8949012424433404292) (371760918660766648927) := by simp only [q11EdgeS005G016082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (371760918660766648927 : Nat) := by decide +kernel
  have hInt3 : ((-26467395371 : Int)-1) * 371760918660766648927 < (-8949012424433404292 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-8949012424433404292 : Int) * 1099511627776 ≤ (-26467395371 : Int) * 371760918660766648927 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G016082P01AtanRatio) = N3.frac (-26467395371) 1099511627776 := root129_rup_cert (-26467395371 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G016082P01AtanUp = N3.frac (-26467395371) (1099511627776) := by simp only [q11EdgeS005G016082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-26467395371 : Int) * 1099511627776 = (-26467395371 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G016082P01AtanRatio) = q11EdgeS005G016082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G016082P01AtanH0 : Rat := ((86175246116852904763047245392448360353271623555427584842829496584034063503181013368133023920772416853126269746503327 : Rat) / (35 * 2 ^ 380))
def q11EdgeS005G016082P01AtanH1 : Rat := ((1140343703501703700373835754284965394019510927736798289052101369813024120075807037574002982651 : Rat) / (105 * 2 ^ 304))
def q11EdgeS005G016082P01AtanH2 : Rat := ((3018264814889304584925546298642999066985320592857160799132791245047247 : Rat) / (35 * 2 ^ 228))
def q11EdgeS005G016082P01AtanH3 : Rat := ((5706419003469183872557934577406434688149474661 : Rat) / (7 * 2 ^ 152))
def q11EdgeS005G016082P01AtanH4 : Rat := ((75522041526141596696605 : Rat) / (9 * 2 ^ 76))
def q11EdgeS005G016082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G016082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G016082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G016082P01AtanP1 : Rat := ((43782688611110438649 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G016082P01AtanP2 : Rat := ((1916923822017459711280585249773192945201 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G016082P01AtanP3 : Rat := ((83928078790610126821375352745585122989871648791095329473449 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G016082P01AtanP4 : Rat := ((3674596939418025556958296824302108703138808567575181665528359210606596588930401 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G016082P01AtanP5 : Rat := ((160883733569878862042353815760087349590816409076708922271257132376812908738040615532132492841468249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G016082P01AtanP6 : Rat := ((7043922409482861407972937977529183645487552058885541223513316973108689549114102616680916499359688062608826063595955601 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G016082P01AtanH6_exact : hsum (-q11EdgeS005G016082P01AtanDown ^ 2) 6 0 = q11EdgeS005G016082P01AtanH6 := by
  have hBridge1 : q11EdgeS005G016082P01AtanDown = N3.frac (-6616848843) (274877906944) := by simp only [q11EdgeS005G016082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6616848843 : Int) * (-6616848843 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (43782688611110438649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G016082P01AtanDown * q11EdgeS005G016082P01AtanDown) = N3.frac (43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P01AtanDown ^ 2) = (q11EdgeS005G016082P01AtanDown * q11EdgeS005G016082P01AtanDown) := pow_two q11EdgeS005G016082P01AtanDown
  have hBridge8 : (q11EdgeS005G016082P01AtanDown ^ 2) = N3.frac (43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P01AtanDown ^ 2)) = N3.frac (-43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G016082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G016082P01AtanH5_exact : hsum (-q11EdgeS005G016082P01AtanDown ^ 2) 5 1 = q11EdgeS005G016082P01AtanH5 := by
  have hBridge1 : q11EdgeS005G016082P01AtanDown = N3.frac (-6616848843) (274877906944) := by simp only [q11EdgeS005G016082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6616848843 : Int) * (-6616848843 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (43782688611110438649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G016082P01AtanDown * q11EdgeS005G016082P01AtanDown) = N3.frac (43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P01AtanDown ^ 2) = (q11EdgeS005G016082P01AtanDown * q11EdgeS005G016082P01AtanDown) := pow_two q11EdgeS005G016082P01AtanDown
  have hBridge8 : (q11EdgeS005G016082P01AtanDown ^ 2) = N3.frac (43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P01AtanDown ^ 2)) = N3.frac (-43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-43782688611110438649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P01AtanDown ^ 2)) * q11EdgeS005G016082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G016082P01AtanDown ^ 2)) * q11EdgeS005G016082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G016082P01AtanDown ^ 2)) * q11EdgeS005G016082P01AtanH6)) = q11EdgeS005G016082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P01AtanDown ^ 2) 5 0 q11EdgeS005G016082P01AtanH6 q11EdgeS005G016082P01AtanH5 q11EdgeS005G016082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_28033a0c2289bb53 : q11EdgeS005G016082P01AtanH4 = N3.frac (75522041526141596696605) (((9 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G016082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P01AtanH4_exact : hsum (-q11EdgeS005G016082P01AtanDown ^ 2) 4 2 = q11EdgeS005G016082P01AtanH4 := by
  have hBridge1 : q11EdgeS005G016082P01AtanDown = N3.frac (-6616848843) (274877906944) := by simp only [q11EdgeS005G016082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6616848843 : Int) * (-6616848843 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (43782688611110438649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G016082P01AtanDown * q11EdgeS005G016082P01AtanDown) = N3.frac (43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P01AtanDown ^ 2) = (q11EdgeS005G016082P01AtanDown * q11EdgeS005G016082P01AtanDown) := pow_two q11EdgeS005G016082P01AtanDown
  have hBridge8 : (q11EdgeS005G016082P01AtanDown ^ 2) = N3.frac (43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P01AtanDown ^ 2)) = N3.frac (-43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P01AtanH4 = N3.frac (75522041526141596696605) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_28033a0c2289bb53
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-43782688611110438649 : Int) * (1 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (-3980244419191858059 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P01AtanDown ^ 2)) * q11EdgeS005G016082P01AtanH5) = N3.frac (-3980244419191858059) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 76 : Nat) : Int) + (-3980244419191858059 : Int) * 9) * (((9 * 2 ^ 76 : Nat) : Int) : Int) = (75522041526141596696605 : Int) * 9 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G016082P01AtanDown ^ 2)) * q11EdgeS005G016082P01AtanH5)) = N3.frac (75522041526141596696605) (((9 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (75522041526141596696605 : Int) * ((9 * 2 ^ 76 : Nat) : Int) = (75522041526141596696605 : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G016082P01AtanDown ^ 2)) * q11EdgeS005G016082P01AtanH5)) = q11EdgeS005G016082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P01AtanDown ^ 2) 4 1 q11EdgeS005G016082P01AtanH5 q11EdgeS005G016082P01AtanH4 q11EdgeS005G016082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_33c8c3a57dd901a3 : q11EdgeS005G016082P01AtanH3 = N3.frac (5706419003469183872557934577406434688149474661) (((7 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G016082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P01AtanH3_exact : hsum (-q11EdgeS005G016082P01AtanDown ^ 2) 3 3 = q11EdgeS005G016082P01AtanH3 := by
  have hBridge1 : q11EdgeS005G016082P01AtanDown = N3.frac (-6616848843) (274877906944) := by simp only [q11EdgeS005G016082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6616848843 : Int) * (-6616848843 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (43782688611110438649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G016082P01AtanDown * q11EdgeS005G016082P01AtanDown) = N3.frac (43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P01AtanDown ^ 2) = (q11EdgeS005G016082P01AtanDown * q11EdgeS005G016082P01AtanDown) := pow_two q11EdgeS005G016082P01AtanDown
  have hBridge8 : (q11EdgeS005G016082P01AtanDown ^ 2) = N3.frac (43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P01AtanDown ^ 2)) = N3.frac (-43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P01AtanH3 = N3.frac (5706419003469183872557934577406434688149474661) (((7 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_33c8c3a57dd901a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P01AtanH4 = N3.frac (75522041526141596696605) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_28033a0c2289bb53
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-43782688611110438649 : Int) * (75522041526141596696605 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (-367395336379378810744185770220836768787405 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P01AtanDown ^ 2)) * q11EdgeS005G016082P01AtanH4) = N3.frac (-367395336379378810744185770220836768787405) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 152 : Nat) : Int) + (-367395336379378810744185770220836768787405 : Int) * 7) * (((7 * 2 ^ 152 : Nat) : Int) : Int) = (5706419003469183872557934577406434688149474661 : Int) * 7 * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G016082P01AtanDown ^ 2)) * q11EdgeS005G016082P01AtanH4)) = N3.frac (5706419003469183872557934577406434688149474661) (((7 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (5706419003469183872557934577406434688149474661 : Int) * ((7 * 2 ^ 152 : Nat) : Int) = (5706419003469183872557934577406434688149474661 : Int) * ((7 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G016082P01AtanDown ^ 2)) * q11EdgeS005G016082P01AtanH4)) = q11EdgeS005G016082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P01AtanDown ^ 2) 3 2 q11EdgeS005G016082P01AtanH4 q11EdgeS005G016082P01AtanH3 q11EdgeS005G016082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ca4f418879dcdb74 : q11EdgeS005G016082P01AtanH2 = N3.frac (3018264814889304584925546298642999066985320592857160799132791245047247) (((35 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G016082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P01AtanH2_exact : hsum (-q11EdgeS005G016082P01AtanDown ^ 2) 2 4 = q11EdgeS005G016082P01AtanH2 := by
  have hBridge1 : q11EdgeS005G016082P01AtanDown = N3.frac (-6616848843) (274877906944) := by simp only [q11EdgeS005G016082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6616848843 : Int) * (-6616848843 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (43782688611110438649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G016082P01AtanDown * q11EdgeS005G016082P01AtanDown) = N3.frac (43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P01AtanDown ^ 2) = (q11EdgeS005G016082P01AtanDown * q11EdgeS005G016082P01AtanDown) := pow_two q11EdgeS005G016082P01AtanDown
  have hBridge8 : (q11EdgeS005G016082P01AtanDown ^ 2) = N3.frac (43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P01AtanDown ^ 2)) = N3.frac (-43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P01AtanH2 = N3.frac (3018264814889304584925546298642999066985320592857160799132791245047247) (((35 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ca4f418879dcdb74
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P01AtanH3 = N3.frac (5706419003469183872557934577406434688149474661) (((7 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_33c8c3a57dd901a3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-43782688611110438649 : Int) * (5706419003469183872557934577406434688149474661 : Int) * (((7 * 2 ^ 228 : Nat) : Int) : Int) = (-249842366313414415431878220639913692407916493476663750162620572989 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((7 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P01AtanDown ^ 2)) * q11EdgeS005G016082P01AtanH3) = N3.frac (-249842366313414415431878220639913692407916493476663750162620572989) (((7 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((7 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 228 : Nat) : Int) + (-249842366313414415431878220639913692407916493476663750162620572989 : Int) * 5) * (((35 * 2 ^ 228 : Nat) : Int) : Int) = (3018264814889304584925546298642999066985320592857160799132791245047247 : Int) * 5 * ((7 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G016082P01AtanDown ^ 2)) * q11EdgeS005G016082P01AtanH3)) = N3.frac (3018264814889304584925546298642999066985320592857160799132791245047247) (((35 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (3018264814889304584925546298642999066985320592857160799132791245047247 : Int) * ((35 * 2 ^ 228 : Nat) : Int) = (3018264814889304584925546298642999066985320592857160799132791245047247 : Int) * ((35 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G016082P01AtanDown ^ 2)) * q11EdgeS005G016082P01AtanH3)) = q11EdgeS005G016082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P01AtanDown ^ 2) 2 3 q11EdgeS005G016082P01AtanH3 q11EdgeS005G016082P01AtanH2 q11EdgeS005G016082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6938079c9b7eb998 : q11EdgeS005G016082P01AtanH1 = N3.frac (1140343703501703700373835754284965394019510927736798289052101369813024120075807037574002982651) (((105 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G016082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P01AtanH1_exact : hsum (-q11EdgeS005G016082P01AtanDown ^ 2) 1 5 = q11EdgeS005G016082P01AtanH1 := by
  have hBridge1 : q11EdgeS005G016082P01AtanDown = N3.frac (-6616848843) (274877906944) := by simp only [q11EdgeS005G016082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6616848843 : Int) * (-6616848843 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (43782688611110438649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G016082P01AtanDown * q11EdgeS005G016082P01AtanDown) = N3.frac (43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P01AtanDown ^ 2) = (q11EdgeS005G016082P01AtanDown * q11EdgeS005G016082P01AtanDown) := pow_two q11EdgeS005G016082P01AtanDown
  have hBridge8 : (q11EdgeS005G016082P01AtanDown ^ 2) = N3.frac (43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P01AtanDown ^ 2)) = N3.frac (-43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P01AtanH1 = N3.frac (1140343703501703700373835754284965394019510927736798289052101369813024120075807037574002982651) (((105 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6938079c9b7eb998
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P01AtanH2 = N3.frac (3018264814889304584925546298642999066985320592857160799132791245047247) (((35 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ca4f418879dcdb74
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-43782688611110438649 : Int) * (3018264814889304584925546298642999066985320592857160799132791245047247 : Int) * (((35 * 2 ^ 304 : Nat) : Int) : Int) = (-132147748536169312164610408095458723103790905375337101379093941809802597220505962899849303 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((35 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P01AtanDown ^ 2)) * q11EdgeS005G016082P01AtanH2) = N3.frac (-132147748536169312164610408095458723103790905375337101379093941809802597220505962899849303) (((35 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((35 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 304 : Nat) : Int) + (-132147748536169312164610408095458723103790905375337101379093941809802597220505962899849303 : Int) * 3) * (((105 * 2 ^ 304 : Nat) : Int) : Int) = (1140343703501703700373835754284965394019510927736798289052101369813024120075807037574002982651 : Int) * 3 * ((35 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G016082P01AtanDown ^ 2)) * q11EdgeS005G016082P01AtanH2)) = N3.frac (1140343703501703700373835754284965394019510927736798289052101369813024120075807037574002982651) (((105 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (1140343703501703700373835754284965394019510927736798289052101369813024120075807037574002982651 : Int) * ((105 * 2 ^ 304 : Nat) : Int) = (1140343703501703700373835754284965394019510927736798289052101369813024120075807037574002982651 : Int) * ((105 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G016082P01AtanDown ^ 2)) * q11EdgeS005G016082P01AtanH2)) = q11EdgeS005G016082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P01AtanDown ^ 2) 1 4 q11EdgeS005G016082P01AtanH2 q11EdgeS005G016082P01AtanH1 q11EdgeS005G016082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1588578df69780be : q11EdgeS005G016082P01AtanH0 = N3.frac (86175246116852904763047245392448360353271623555427584842829496584034063503181013368133023920772416853126269746503327) (((35 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G016082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P01AtanH0_exact : hsum (-q11EdgeS005G016082P01AtanDown ^ 2) 0 6 = q11EdgeS005G016082P01AtanH0 := by
  have hBridge1 : q11EdgeS005G016082P01AtanDown = N3.frac (-6616848843) (274877906944) := by simp only [q11EdgeS005G016082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6616848843 : Int) * (-6616848843 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (43782688611110438649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G016082P01AtanDown * q11EdgeS005G016082P01AtanDown) = N3.frac (43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P01AtanDown ^ 2) = (q11EdgeS005G016082P01AtanDown * q11EdgeS005G016082P01AtanDown) := pow_two q11EdgeS005G016082P01AtanDown
  have hBridge8 : (q11EdgeS005G016082P01AtanDown ^ 2) = N3.frac (43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P01AtanDown ^ 2)) = N3.frac (-43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P01AtanH0 = N3.frac (86175246116852904763047245392448360353271623555427584842829496584034063503181013368133023920772416853126269746503327) (((35 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1588578df69780be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P01AtanH1 = N3.frac (1140343703501703700373835754284965394019510927736798289052101369813024120075807037574002982651) (((105 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6938079c9b7eb998
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-43782688611110438649 : Int) * (1140343703501703700373835754284965394019510927736798289052101369813024120075807037574002982651 : Int) * (((35 * 2 ^ 380 : Nat) : Int) : Int) = (-16642437760018513813154826615794845340306098715579743307395237753452871969134844335683511788336111138228982292833 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((105 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P01AtanDown ^ 2)) * q11EdgeS005G016082P01AtanH1) = N3.frac (-16642437760018513813154826615794845340306098715579743307395237753452871969134844335683511788336111138228982292833) (((35 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 380 : Nat) : Int) + (-16642437760018513813154826615794845340306098715579743307395237753452871969134844335683511788336111138228982292833 : Int) * 1) * (((35 * 2 ^ 380 : Nat) : Int) : Int) = (86175246116852904763047245392448360353271623555427584842829496584034063503181013368133023920772416853126269746503327 : Int) * 1 * ((35 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G016082P01AtanDown ^ 2)) * q11EdgeS005G016082P01AtanH1)) = N3.frac (86175246116852904763047245392448360353271623555427584842829496584034063503181013368133023920772416853126269746503327) (((35 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (86175246116852904763047245392448360353271623555427584842829496584034063503181013368133023920772416853126269746503327 : Int) * ((35 * 2 ^ 380 : Nat) : Int) = (86175246116852904763047245392448360353271623555427584842829496584034063503181013368133023920772416853126269746503327 : Int) * ((35 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G016082P01AtanDown ^ 2)) * q11EdgeS005G016082P01AtanH1)) = q11EdgeS005G016082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P01AtanDown ^ 2) 0 5 q11EdgeS005G016082P01AtanH1 q11EdgeS005G016082P01AtanH0 q11EdgeS005G016082P01AtanH1_exact hBridge33
theorem q11EdgeS005G016082P01AtanP0_exact : (q11EdgeS005G016082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G016082P01AtanP0 := by
  have hBridge1 : q11EdgeS005G016082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G016082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d5d9f511cf30b3d6 : q11EdgeS005G016082P01AtanP1 = N3.frac (43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G016082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P01AtanP1_exact : (q11EdgeS005G016082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G016082P01AtanP1 := by
  have hBridge1 : q11EdgeS005G016082P01AtanP1 = N3.frac (43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d5d9f511cf30b3d6
  have hBridge2 : q11EdgeS005G016082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P01AtanDown = N3.frac (-6616848843) (274877906944) := by simp only [q11EdgeS005G016082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6616848843 : Int) * (-6616848843 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (43782688611110438649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G016082P01AtanDown * q11EdgeS005G016082P01AtanDown) = N3.frac (43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P01AtanDown ^ 2) = (q11EdgeS005G016082P01AtanDown * q11EdgeS005G016082P01AtanDown) := pow_two q11EdgeS005G016082P01AtanDown
  have hBridge10 : (q11EdgeS005G016082P01AtanDown ^ 2) = N3.frac (43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (43782688611110438649 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (43782688611110438649 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P01AtanP0 * (q11EdgeS005G016082P01AtanDown ^ 2)) = N3.frac (43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43782688611110438649 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (43782688611110438649 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P01AtanP0 * (q11EdgeS005G016082P01AtanDown ^ 2)) = q11EdgeS005G016082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P01AtanDown ^ 2) 0 q11EdgeS005G016082P01AtanP0 q11EdgeS005G016082P01AtanP1 q11EdgeS005G016082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cede15a808ac3326 : q11EdgeS005G016082P01AtanP2 = N3.frac (1916923822017459711280585249773192945201) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G016082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P01AtanP2_exact : (q11EdgeS005G016082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G016082P01AtanP2 := by
  have hBridge1 : q11EdgeS005G016082P01AtanP2 = N3.frac (1916923822017459711280585249773192945201) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cede15a808ac3326
  have hBridge2 : q11EdgeS005G016082P01AtanP1 = N3.frac (43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d5d9f511cf30b3d6
  have hBridge3 : q11EdgeS005G016082P01AtanDown = N3.frac (-6616848843) (274877906944) := by simp only [q11EdgeS005G016082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6616848843 : Int) * (-6616848843 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (43782688611110438649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G016082P01AtanDown * q11EdgeS005G016082P01AtanDown) = N3.frac (43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P01AtanDown ^ 2) = (q11EdgeS005G016082P01AtanDown * q11EdgeS005G016082P01AtanDown) := pow_two q11EdgeS005G016082P01AtanDown
  have hBridge10 : (q11EdgeS005G016082P01AtanDown ^ 2) = N3.frac (43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43782688611110438649 : Int) * (43782688611110438649 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (1916923822017459711280585249773192945201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P01AtanP1 * (q11EdgeS005G016082P01AtanDown ^ 2)) = N3.frac (1916923822017459711280585249773192945201) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1916923822017459711280585249773192945201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (1916923822017459711280585249773192945201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P01AtanP1 * (q11EdgeS005G016082P01AtanDown ^ 2)) = q11EdgeS005G016082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P01AtanDown ^ 2) 1 q11EdgeS005G016082P01AtanP1 q11EdgeS005G016082P01AtanP2 q11EdgeS005G016082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_93e07bdb72bbf90c : q11EdgeS005G016082P01AtanP3 = N3.frac (83928078790610126821375352745585122989871648791095329473449) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G016082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P01AtanP3_exact : (q11EdgeS005G016082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G016082P01AtanP3 := by
  have hBridge1 : q11EdgeS005G016082P01AtanP3 = N3.frac (83928078790610126821375352745585122989871648791095329473449) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_93e07bdb72bbf90c
  have hBridge2 : q11EdgeS005G016082P01AtanP2 = N3.frac (1916923822017459711280585249773192945201) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cede15a808ac3326
  have hBridge3 : q11EdgeS005G016082P01AtanDown = N3.frac (-6616848843) (274877906944) := by simp only [q11EdgeS005G016082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6616848843 : Int) * (-6616848843 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (43782688611110438649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G016082P01AtanDown * q11EdgeS005G016082P01AtanDown) = N3.frac (43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P01AtanDown ^ 2) = (q11EdgeS005G016082P01AtanDown * q11EdgeS005G016082P01AtanDown) := pow_two q11EdgeS005G016082P01AtanDown
  have hBridge10 : (q11EdgeS005G016082P01AtanDown ^ 2) = N3.frac (43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1916923822017459711280585249773192945201 : Int) * (43782688611110438649 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (83928078790610126821375352745585122989871648791095329473449 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P01AtanP2 * (q11EdgeS005G016082P01AtanDown ^ 2)) = N3.frac (83928078790610126821375352745585122989871648791095329473449) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (83928078790610126821375352745585122989871648791095329473449 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (83928078790610126821375352745585122989871648791095329473449 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P01AtanP2 * (q11EdgeS005G016082P01AtanDown ^ 2)) = q11EdgeS005G016082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P01AtanDown ^ 2) 2 q11EdgeS005G016082P01AtanP2 q11EdgeS005G016082P01AtanP3 q11EdgeS005G016082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_39d34c3f718a67f7 : q11EdgeS005G016082P01AtanP4 = N3.frac (3674596939418025556958296824302108703138808567575181665528359210606596588930401) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G016082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P01AtanP4_exact : (q11EdgeS005G016082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G016082P01AtanP4 := by
  have hBridge1 : q11EdgeS005G016082P01AtanP4 = N3.frac (3674596939418025556958296824302108703138808567575181665528359210606596588930401) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_39d34c3f718a67f7
  have hBridge2 : q11EdgeS005G016082P01AtanP3 = N3.frac (83928078790610126821375352745585122989871648791095329473449) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_93e07bdb72bbf90c
  have hBridge3 : q11EdgeS005G016082P01AtanDown = N3.frac (-6616848843) (274877906944) := by simp only [q11EdgeS005G016082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6616848843 : Int) * (-6616848843 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (43782688611110438649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G016082P01AtanDown * q11EdgeS005G016082P01AtanDown) = N3.frac (43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P01AtanDown ^ 2) = (q11EdgeS005G016082P01AtanDown * q11EdgeS005G016082P01AtanDown) := pow_two q11EdgeS005G016082P01AtanDown
  have hBridge10 : (q11EdgeS005G016082P01AtanDown ^ 2) = N3.frac (43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (83928078790610126821375352745585122989871648791095329473449 : Int) * (43782688611110438649 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (3674596939418025556958296824302108703138808567575181665528359210606596588930401 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P01AtanP3 * (q11EdgeS005G016082P01AtanDown ^ 2)) = N3.frac (3674596939418025556958296824302108703138808567575181665528359210606596588930401) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3674596939418025556958296824302108703138808567575181665528359210606596588930401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (3674596939418025556958296824302108703138808567575181665528359210606596588930401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P01AtanP3 * (q11EdgeS005G016082P01AtanDown ^ 2)) = q11EdgeS005G016082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P01AtanDown ^ 2) 3 q11EdgeS005G016082P01AtanP3 q11EdgeS005G016082P01AtanP4 q11EdgeS005G016082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_265f434b798a3bed : q11EdgeS005G016082P01AtanP5 = N3.frac (160883733569878862042353815760087349590816409076708922271257132376812908738040615532132492841468249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G016082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P01AtanP5_exact : (q11EdgeS005G016082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G016082P01AtanP5 := by
  have hBridge1 : q11EdgeS005G016082P01AtanP5 = N3.frac (160883733569878862042353815760087349590816409076708922271257132376812908738040615532132492841468249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_265f434b798a3bed
  have hBridge2 : q11EdgeS005G016082P01AtanP4 = N3.frac (3674596939418025556958296824302108703138808567575181665528359210606596588930401) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_39d34c3f718a67f7
  have hBridge3 : q11EdgeS005G016082P01AtanDown = N3.frac (-6616848843) (274877906944) := by simp only [q11EdgeS005G016082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6616848843 : Int) * (-6616848843 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (43782688611110438649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G016082P01AtanDown * q11EdgeS005G016082P01AtanDown) = N3.frac (43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P01AtanDown ^ 2) = (q11EdgeS005G016082P01AtanDown * q11EdgeS005G016082P01AtanDown) := pow_two q11EdgeS005G016082P01AtanDown
  have hBridge10 : (q11EdgeS005G016082P01AtanDown ^ 2) = N3.frac (43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3674596939418025556958296824302108703138808567575181665528359210606596588930401 : Int) * (43782688611110438649 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (160883733569878862042353815760087349590816409076708922271257132376812908738040615532132492841468249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P01AtanP4 * (q11EdgeS005G016082P01AtanDown ^ 2)) = N3.frac (160883733569878862042353815760087349590816409076708922271257132376812908738040615532132492841468249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (160883733569878862042353815760087349590816409076708922271257132376812908738040615532132492841468249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (160883733569878862042353815760087349590816409076708922271257132376812908738040615532132492841468249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P01AtanP4 * (q11EdgeS005G016082P01AtanDown ^ 2)) = q11EdgeS005G016082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P01AtanDown ^ 2) 4 q11EdgeS005G016082P01AtanP4 q11EdgeS005G016082P01AtanP5 q11EdgeS005G016082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e576c718593cc271 : q11EdgeS005G016082P01AtanP6 = N3.frac (7043922409482861407972937977529183645487552058885541223513316973108689549114102616680916499359688062608826063595955601) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G016082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P01AtanP6_exact : (q11EdgeS005G016082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G016082P01AtanP6 := by
  have hBridge1 : q11EdgeS005G016082P01AtanP6 = N3.frac (7043922409482861407972937977529183645487552058885541223513316973108689549114102616680916499359688062608826063595955601) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e576c718593cc271
  have hBridge2 : q11EdgeS005G016082P01AtanP5 = N3.frac (160883733569878862042353815760087349590816409076708922271257132376812908738040615532132492841468249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_265f434b798a3bed
  have hBridge3 : q11EdgeS005G016082P01AtanDown = N3.frac (-6616848843) (274877906944) := by simp only [q11EdgeS005G016082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6616848843 : Int) * (-6616848843 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (43782688611110438649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G016082P01AtanDown * q11EdgeS005G016082P01AtanDown) = N3.frac (43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P01AtanDown ^ 2) = (q11EdgeS005G016082P01AtanDown * q11EdgeS005G016082P01AtanDown) := pow_two q11EdgeS005G016082P01AtanDown
  have hBridge10 : (q11EdgeS005G016082P01AtanDown ^ 2) = N3.frac (43782688611110438649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (160883733569878862042353815760087349590816409076708922271257132376812908738040615532132492841468249 : Int) * (43782688611110438649 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (7043922409482861407972937977529183645487552058885541223513316973108689549114102616680916499359688062608826063595955601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P01AtanP5 * (q11EdgeS005G016082P01AtanDown ^ 2)) = N3.frac (7043922409482861407972937977529183645487552058885541223513316973108689549114102616680916499359688062608826063595955601) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7043922409482861407972937977529183645487552058885541223513316973108689549114102616680916499359688062608826063595955601 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (7043922409482861407972937977529183645487552058885541223513316973108689549114102616680916499359688062608826063595955601 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P01AtanP5 * (q11EdgeS005G016082P01AtanDown ^ 2)) = q11EdgeS005G016082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P01AtanDown ^ 2) 5 q11EdgeS005G016082P01AtanP5 q11EdgeS005G016082P01AtanP6 q11EdgeS005G016082P01AtanP5_exact hBridge19
def q11EdgeS005G016082P01AtanSeries : QI := ⟨((-560088645985612652097712761780915209898299557150114844584233132806394076798281914812940991476979826966639234877490146784041103304204769350301109123153 : Rat) / (455 * 2 ^ 494)), ((-560088645964447108442962089238943109551103609115502076444781912720175347906145396036476389330780014659662652209632998801012643641745721724218914965423 : Rat) / (455 * 2 ^ 494))⟩
def q11EdgeS005G016082P01AtanShifted : QI := ⟨((490283616913089818245325206453042233458490629241444507465106104703846609018425021634490296677054692884436249883074881227653437550067508418316535591882369369118392959 : Rat) / (43392181396484375 * 2 ^ 494)), ((490283616915108321787395041662697553393473500205149588793024309886722581419815294529977271828481845387852604948717819623870557692279211946314935519426181923714055553 : Rat) / (43392181396484375 * 2 ^ 494))⟩
def q11EdgeS005G016082P01AtanPositive : QI := ⟨((490283616913089818245325206453042233458490629241444507465106104703846609018425021634490296677054692884436249883074881227653437550067508418316535591882369369118392959 : Rat) / (43392181396484375 * 2 ^ 494)), ((490283616915108321787395041662697553393473500205149588793024309886722581419815294529977271828481845387852604948717819623870557692279211946314935519426181923714055553 : Rat) / (43392181396484375 * 2 ^ 494))⟩
def q11EdgeS005G016082P01AtanValue : QI := ⟨((242894603773 : Rat) / 1099511627776), ((242894603775 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1110adfd8be0b21e : q11EdgeS005G016082P01AtanSeries.lo = N3.frac (-560088645985612652097712761780915209898299557150114844584233132806394076798281914812940991476979826966639234877490146784041103304204769350301109123153) (((455 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G016082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4a6f81c4f4ddd4de : q11EdgeS005G016082P01AtanSeries.hi = N3.frac (-560088645964447108442962089238943109551103609115502076444781912720175347906145396036476389330780014659662652209632998801012643641745721724218914965423) (((455 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G016082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P01AtanSeries_exact : atser q11EdgeS005G016082P01AtanRatio = q11EdgeS005G016082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G016082P01AtanRatio q11EdgeS005G016082P01AtanDown q11EdgeS005G016082P01AtanUp q11EdgeS005G016082P01AtanH0 q11EdgeS005G016082P01AtanP6 q11EdgeS005G016082P01AtanSeries
    q11EdgeS005G016082P01AtanDown_exact q11EdgeS005G016082P01AtanUp_exact q11EdgeS005G016082P01AtanH0_exact q11EdgeS005G016082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P01AtanDown = N3.frac (-6616848843) (274877906944) := by simp only [q11EdgeS005G016082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G016082P01AtanUp = N3.frac (-26467395371) (1099511627776) := by simp only [q11EdgeS005G016082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G016082P01AtanH0 = N3.frac (86175246116852904763047245392448360353271623555427584842829496584034063503181013368133023920772416853126269746503327) (((35 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1588578df69780be
  have hBridge7 : q11EdgeS005G016082P01AtanP6 = N3.frac (7043922409482861407972937977529183645487552058885541223513316973108689549114102616680916499359688062608826063595955601) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e576c718593cc271
  have hInt8 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-6616848843 : Int) * 1 < (0 : Int) * 274877906944 := by decide +kernel
  have hBridge11 : q11EdgeS005G016082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (-6616848843 : Int) * (86175246116852904763047245392448360353271623555427584842829496584034063503181013368133023920772416853126269746503327 : Int) * (((35 * 2 ^ 418 : Nat) : Int) : Int) = (-570208577563538385682558354829359014140792413587462561137560691318338245363611815124498532400254290120922258905056442555600661 : Int) * 274877906944 * ((35 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G016082P01AtanDown * q11EdgeS005G016082P01AtanH0) = N3.frac (-570208577563538385682558354829359014140792413587462561137560691318338245363611815124498532400254290120922258905056442555600661) (((35 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G016082P01AtanDown) = N3.frac (6616848843) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-6616848843) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (6616848843 : Int) * (7043922409482861407972937977529183645487552058885541223513316973108689549114102616680916499359688062608826063595955601 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (46608569845368443735675085631924738803378831011739061314232895808606494556301841574168394838967762197914122300493143237956219643 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G016082P01AtanDown) * q11EdgeS005G016082P01AtanP6) = N3.frac (46608569845368443735675085631924738803378831011739061314232895808606494556301841574168394838967762197914122300493143237956219643) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (46608569845368443735675085631924738803378831011739061314232895808606494556301841574168394838967762197914122300493143237956219643 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (46608569845368443735675085631924738803378831011739061314232895808606494556301841574168394838967762197914122300493143237956219643 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G016082P01AtanDown) * q11EdgeS005G016082P01AtanP6) / (13 : Rat)) = N3.frac (46608569845368443735675085631924738803378831011739061314232895808606494556301841574168394838967762197914122300493143237956219643) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((35 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt33 : ((-570208577563538385682558354829359014140792413587462561137560691318338245363611815124498532400254290120922258905056442555600661 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (46608569845368443735675085631924738803378831011739061314232895808606494556301841574168394838967762197914122300493143237956219643 : Int) * ((35 * 2 ^ 418 : Nat) : Int)) * (((455 * 2 ^ 494 : Nat) : Int) : Int) = (-560088645985612652097712761780915209898299557150114844584233132806394076798281914812940991476979826966639234877490146784041103304204769350301109123153 : Int) * ((35 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G016082P01AtanDown * q11EdgeS005G016082P01AtanH0) - (((-q11EdgeS005G016082P01AtanDown) * q11EdgeS005G016082P01AtanP6) / (13 : Rat))) = N3.frac (-560088645985612652097712761780915209898299557150114844584233132806394076798281914812940991476979826966639234877490146784041103304204769350301109123153) (((455 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((35 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt38 : ((-570208577563538385682558354829359014140792413587462561137560691318338245363611815124498532400254290120922258905056442555600661 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (46608569845368443735675085631924738803378831011739061314232895808606494556301841574168394838967762197914122300493143237956219643 : Int) * ((35 * 2 ^ 418 : Nat) : Int)) * (((455 * 2 ^ 494 : Nat) : Int) : Int) = (-560088645985612652094450161891739418836802301155880112867996614635572342506285612106338536858038698056447447238762403430187114743170249323644173748143 : Int) * ((35 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G016082P01AtanDown * q11EdgeS005G016082P01AtanH0) + (((-q11EdgeS005G016082P01AtanDown) * q11EdgeS005G016082P01AtanP6) / (13 : Rat))) = N3.frac (-560088645985612652094450161891739418836802301155880112867996614635572342506285612106338536858038698056447447238762403430187114743170249323644173748143) (((455 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-26467395371 : Int) * 274877906944 - (-6616848843 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge44 : (q11EdgeS005G016082P01AtanUp - q11EdgeS005G016082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt48 : ((-560088645985612652094450161891739418836802301155880112867996614635572342506285612106338536858038698056447447238762403430187114743170249323644173748143 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 494 : Nat) : Int)) * (((455 * 2 ^ 494 : Nat) : Int) : Int) = (-560088645964447108442962089238943109551103609115502076444781912720175347906145396036476389330780014659662652209632998801012643641745721724218914965423 : Int) * ((455 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G016082P01AtanDown * q11EdgeS005G016082P01AtanH0) + (((-q11EdgeS005G016082P01AtanDown) * q11EdgeS005G016082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G016082P01AtanUp - q11EdgeS005G016082P01AtanDown)) = N3.frac (-560088645964447108442962089238943109551103609115502076444781912720175347906145396036476389330780014659662652209632998801012643641745721724218914965423) (((455 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G016082P01AtanSeries.lo = N3.frac (-560088645985612652097712761780915209898299557150114844584233132806394076798281914812940991476979826966639234877490146784041103304204769350301109123153) (((455 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1110adfd8be0b21e
  have hBridge53 : q11EdgeS005G016082P01AtanSeries.hi = N3.frac (-560088645964447108442962089238943109551103609115502076444781912720175347906145396036476389330780014659662652209632998801012643641745721724218914965423) (((455 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4a6f81c4f4ddd4de
  have hInt54 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt56 : (-560088645985612652097712761780915209898299557150114844584233132806394076798281914812940991476979826966639234877490146784041103304204769350301109123153 : Int) * ((455 * 2 ^ 494 : Nat) : Int) = (-560088645985612652097712761780915209898299557150114844584233132806394076798281914812940991476979826966639234877490146784041103304204769350301109123153 : Int) * ((455 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G016082P01AtanDown * q11EdgeS005G016082P01AtanH0) - (((-q11EdgeS005G016082P01AtanDown) * q11EdgeS005G016082P01AtanP6) / (13 : Rat))) = q11EdgeS005G016082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt60 : (-560088645964447108442962089238943109551103609115502076444781912720175347906145396036476389330780014659662652209632998801012643641745721724218914965423 : Int) * ((455 * 2 ^ 494 : Nat) : Int) = (-560088645964447108442962089238943109551103609115502076444781912720175347906145396036476389330780014659662652209632998801012643641745721724218914965423 : Int) * ((455 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G016082P01AtanDown * q11EdgeS005G016082P01AtanH0) + (((-q11EdgeS005G016082P01AtanDown) * q11EdgeS005G016082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G016082P01AtanUp - q11EdgeS005G016082P01AtanDown)) = q11EdgeS005G016082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_95740da4b1bcd46a : q11EdgeS005G016082P01AtanShifted.lo = N3.frac (490283616913089818245325206453042233458490629241444507465106104703846609018425021634490296677054692884436249883074881227653437550067508418316535591882369369118392959) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G016082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_49e6295e4cf1ef88 : q11EdgeS005G016082P01AtanShifted.hi = N3.frac (490283616915108321787395041662697553393473500205149588793024309886722581419815294529977271828481845387852604948717819623870557692279211946314935519426181923714055553) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G016082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P01AtanShifted_exact : atanS q11EdgeS005G016082P01AtanReduced = q11EdgeS005G016082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G016082P01AtanReduced q11EdgeS005G016082P01AtanRatio q11EdgeS005G016082P01AtanIndex q11EdgeS005G016082P01AtanSeries q11EdgeS005G016082P01AtanShifted
    q11EdgeS005G016082P01AtanIndex_exact q11EdgeS005G016082P01AtanRatio_exact q11EdgeS005G016082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G016082P01AtanSeries.lo = N3.frac (-560088645985612652097712761780915209898299557150114844584233132806394076798281914812940991476979826966639234877490146784041103304204769350301109123153) (((455 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1110adfd8be0b21e
  have hBridge9 : q11EdgeS005G016082P01AtanSeries.hi = N3.frac (-560088645964447108442962089238943109551103609115502076444781912720175347906145396036476389330780014659662652209632998801012643641745721724218914965423) (((455 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4a6f81c4f4ddd4de
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt12 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt13 : ((244978663126864154172 : Int) * ((455 * 2 ^ 494 : Nat) : Int) + (-560088645985612652097712761780915209898299557150114844584233132806394076798281914812940991476979826966639234877490146784041103304204769350301109123153 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) = (490283616913089818245325206453042233458490629241444507465106104703846609018425021634490296677054692884436249883074881227653437550067508418316535591882369369118392959 : Int) * 1000000000000000000000 * ((455 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G016082P01AtanSeries.lo) = N3.frac (490283616913089818245325206453042233458490629241444507465106104703846609018425021634490296677054692884436249883074881227653437550067508418316535591882369369118392959) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt17 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt18 : ((244978663126864154174 : Int) * ((455 * 2 ^ 494 : Nat) : Int) + (-560088645964447108442962089238943109551103609115502076444781912720175347906145396036476389330780014659662652209632998801012643641745721724218914965423 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) = (490283616915108321787395041662697553393473500205149588793024309886722581419815294529977271828481845387852604948717819623870557692279211946314935519426181923714055553 : Int) * 1000000000000000000000 * ((455 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G016082P01AtanSeries.hi) = N3.frac (490283616915108321787395041662697553393473500205149588793024309886722581419815294529977271828481845387852604948717819623870557692279211946314935519426181923714055553) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G016082P01AtanShifted.lo = N3.frac (490283616913089818245325206453042233458490629241444507465106104703846609018425021634490296677054692884436249883074881227653437550067508418316535591882369369118392959) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_95740da4b1bcd46a
  have hBridge21 : q11EdgeS005G016082P01AtanShifted.hi = N3.frac (490283616915108321787395041662697553393473500205149588793024309886722581419815294529977271828481845387852604948717819623870557692279211946314935519426181923714055553) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_49e6295e4cf1ef88
  have hInt22 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt23 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt24 : (490283616913089818245325206453042233458490629241444507465106104703846609018425021634490296677054692884436249883074881227653437550067508418316535591882369369118392959 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) = (490283616913089818245325206453042233458490629241444507465106104703846609018425021634490296677054692884436249883074881227653437550067508418316535591882369369118392959 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G016082P01AtanSeries.lo) = q11EdgeS005G016082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt27 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt28 : (490283616915108321787395041662697553393473500205149588793024309886722581419815294529977271828481845387852604948717819623870557692279211946314935519426181923714055553 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) = (490283616915108321787395041662697553393473500205149588793024309886722581419815294529977271828481845387852604948717819623870557692279211946314935519426181923714055553 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G016082P01AtanSeries.hi) = q11EdgeS005G016082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G016082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9657419e9536bc3e : q11EdgeS005G016082P01AtanPositive.lo = N3.frac (490283616913089818245325206453042233458490629241444507465106104703846609018425021634490296677054692884436249883074881227653437550067508418316535591882369369118392959) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G016082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2aa0a6b2df2ce8b2 : q11EdgeS005G016082P01AtanPositive.hi = N3.frac (490283616915108321787395041662697553393473500205149588793024309886722581419815294529977271828481845387852604948717819623870557692279211946314935519426181923714055553) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G016082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P01AtanPositive_exact : atanP q11EdgeS005G016082P01AtanMagnitude = q11EdgeS005G016082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G016082P01AtanMagnitude q11EdgeS005G016082P01AtanReduced q11EdgeS005G016082P01AtanShifted q11EdgeS005G016082P01AtanPositive
    q11EdgeS005G016082P01AtanReduced_exact q11EdgeS005G016082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P01AtanMagnitude = N3.frac (19762639350766648927) (87999569827500000000) := by simp only [q11EdgeS005G016082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (87999569827500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (19762639350766648927 : Int) * 1 ≤ (1 : Int) * 87999569827500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G016082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082P01AtanShifted.lo = N3.frac (490283616913089818245325206453042233458490629241444507465106104703846609018425021634490296677054692884436249883074881227653437550067508418316535591882369369118392959) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_95740da4b1bcd46a
  have hBridge10 : q11EdgeS005G016082P01AtanShifted.hi = N3.frac (490283616915108321787395041662697553393473500205149588793024309886722581419815294529977271828481845387852604948717819623870557692279211946314935519426181923714055553) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_49e6295e4cf1ef88
  have hBridge11 : q11EdgeS005G016082P01AtanPositive.lo = N3.frac (490283616913089818245325206453042233458490629241444507465106104703846609018425021634490296677054692884436249883074881227653437550067508418316535591882369369118392959) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9657419e9536bc3e
  have hBridge12 : q11EdgeS005G016082P01AtanPositive.hi = N3.frac (490283616915108321787395041662697553393473500205149588793024309886722581419815294529977271828481845387852604948717819623870557692279211946314935519426181923714055553) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2aa0a6b2df2ce8b2
  have hInt13 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt14 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt15 : (490283616913089818245325206453042233458490629241444507465106104703846609018425021634490296677054692884436249883074881227653437550067508418316535591882369369118392959 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) = (490283616913089818245325206453042233458490629241444507465106104703846609018425021634490296677054692884436249883074881227653437550067508418316535591882369369118392959 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G016082P01AtanShifted.lo = q11EdgeS005G016082P01AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt18 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt19 : (490283616915108321787395041662697553393473500205149588793024309886722581419815294529977271828481845387852604948717819623870557692279211946314935519426181923714055553 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) = (490283616915108321787395041662697553393473500205149588793024309886722581419815294529977271828481845387852604948717819623870557692279211946314935519426181923714055553 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G016082P01AtanShifted.hi = q11EdgeS005G016082P01AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G016082P01AtanValue_exact : atanI q11EdgeS005G016082P01AtanArgument = q11EdgeS005G016082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G016082P01AtanArgument q11EdgeS005G016082P01AtanMagnitude q11EdgeS005G016082P01AtanPositive q11EdgeS005G016082P01AtanValue
    q11EdgeS005G016082P01AtanMagnitude_exact q11EdgeS005G016082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P01AtanArgument = N3.frac (19762639350766648927) (87999569827500000000) := by simp only [q11EdgeS005G016082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (87999569827500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 87999569827500000000 ≤ (19762639350766648927 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G016082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082P01AtanPositive.lo = N3.frac (490283616913089818245325206453042233458490629241444507465106104703846609018425021634490296677054692884436249883074881227653437550067508418316535591882369369118392959) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9657419e9536bc3e
  have hBridge10 : q11EdgeS005G016082P01AtanPositive.hi = N3.frac (490283616915108321787395041662697553393473500205149588793024309886722581419815294529977271828481845387852604948717819623870557692279211946314935519426181923714055553) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2aa0a6b2df2ce8b2
  have hInt11 : 0 < ((43392181396484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt12 : (242894603773 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) ≤ (490283616913089818245325206453042233458490629241444507465106104703846609018425021634490296677054692884436249883074881227653437550067508418316535591882369369118392959 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1496284788446167552806897193868918923069698652100762488099650032030632587003518281181716619827559376064464794611066569898829547116596774345268100955046428411307229184 rfl
  have hInt13 : (490283616913089818245325206453042233458490629241444507465106104703846609018425021634490296677054692884436249883074881227653437550067508418316535591882369369118392959 : Int) * 1099511627776 < ((242894603773 : Int)+1) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 723083321544108174190957086687160247423445339950115439464281868953030133563658839372563500319141947181974664233058451065902998092897240989672571044953571588692770815 rfl
  have hBridge14 : (rdn q11EdgeS005G016082P01AtanPositive.lo) = N3.frac (242894603773) 1099511627776 := root129_rdn_cert (242894603773 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((43392181396484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt16 : ((242894603775 : Int)-1) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) < (490283616915108321787395041662697553393473500205149588793024309886722581419815294529977271828481845387852604948717819623870557692279211946314935519426181923714055553 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1496284793668718033445241966923918692557694446911693974544038307218440463206077933579569038196768012103875863791318157216243756774545454467465228415548276649521840127 rfl
  have hInt17 : (490283616915108321787395041662697553393473500205149588793024309886722581419815294529977271828481845387852604948717819623870557692279211946314935519426181923714055553 : Int) * 1099511627776 ≤ (242894603775 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 723083316321557693552612313632160477935449545139183953019893593765222257361099186974711081949933311142563595052806863748488788434948560867475443584451723350478159872 rfl
  have hBridge18 : (rup q11EdgeS005G016082P01AtanPositive.hi) = N3.frac (242894603775) 1099511627776 := root129_rup_cert (242894603775 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G016082P01AtanValue.lo = N3.frac (242894603773) (1099511627776) := by simp only [q11EdgeS005G016082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G016082P01AtanValue.hi = N3.frac (242894603775) (1099511627776) := by simp only [q11EdgeS005G016082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (242894603773 : Int) * 1099511627776 = (242894603773 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G016082P01AtanPositive.lo) = q11EdgeS005G016082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (242894603775 : Int) * 1099511627776 = (242894603775 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G016082P01AtanPositive.hi) = q11EdgeS005G016082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G016082P01 : EV := ⟨⟨((1744401893 : Rat) / 137438953472), ((13955215147 : Rat) / 1099511627776)⟩, ⟨((154616400351 : Rat) / 2199023255552), ((154616400353 : Rat) / 2199023255552)⟩, ⟨((242894603773 : Rat) / 1099511627776), ((242894603775 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G016082P01AtU_exact : edge q11EdgeS005G016082P01U q11EdgeS005G016082Y = q11EdgeS005G016082P01 := by
  refine q11Edge082_exact q11EdgeS005G016082P01U q11EdgeS005G016082Y q11EdgeS005G016082P01LogArgument q11EdgeS005G016082P01AtanArgument q11EdgeS005G016082P01LogValue q11EdgeS005G016082P01AtanValue q11EdgeS005G016082P01
    q11EdgeS005G016082P01LogArgument_exact q11EdgeS005G016082P01AtanArgument_exact q11EdgeS005G016082P01LogValue_exact q11EdgeS005G016082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P01U = N3.frac (19762639350766648927) (84067708776148802500) := by simp only [q11EdgeS005G016082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G016082Y = N3.frac (35199827931000000) (33627083510459521) := by simp only [q11EdgeS005G016082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (84067708776148802500 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 84067708776148802500 ≤ (19762639350766648927 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G016082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (33627083510459521 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 33627083510459521 ≤ (35199827931000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G016082P01LogValue.lo = N3.frac (154616400351) (1099511627776) := by simp only [q11EdgeS005G016082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G016082P01LogValue.hi = N3.frac (154616400353) (1099511627776) := by simp only [q11EdgeS005G016082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (154616400351 : Int) * (2199023255552 : Int) = (154616400351 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P01LogValue.lo) = N3.frac (154616400351) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (154616400353 : Int) * (2199023255552 : Int) = (154616400353 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P01LogValue.hi) = N3.frac (154616400353) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G016082P01AtanValue.lo = N3.frac (242894603773) (1099511627776) := by simp only [q11EdgeS005G016082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G016082P01AtanValue.hi = N3.frac (242894603775) (1099511627776) := by simp only [q11EdgeS005G016082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((154616400351 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2044406855201 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P01LogValue.lo) - (1 : Rat)) = N3.frac (-2044406855201) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (84067708776148802500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (184866846639724181282336276480000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (19762639350766648927 : Int) * (-2044406855201 : Int) * (184866846639724181282336276480000 : Int) = (-40402875365572377081241291019327 : Int) * 84067708776148802500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P01LogValue.lo) - (1 : Rat))) = N3.frac (-40402875365572377081241291019327) (184866846639724181282336276480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (35199827931000000 : Int) * (242894603773 : Int) * (577708895749138066507300864 : Int) = (133591379034031615369734375 : Int) * 33627083510459521 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G016082Y * q11EdgeS005G016082P01AtanValue.lo) = N3.frac (133591379034031615369734375) (577708895749138066507300864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (184866846639724181282336276480000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (184866846639724181282336276480000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-40402875365572377081241291019327 : Int) * 577708895749138066507300864 + (133591379034031615369734375 : Int) * 184866846639724181282336276480000) * (184866846639724181282336276480000 : Int) = (2346365925317739837073708980673 : Int) * 184866846639724181282336276480000 * 577708895749138066507300864 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P01AtanValue.lo)) = N3.frac (2346365925317739837073708980673) (184866846639724181282336276480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((154616400353 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2044406855199 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P01LogValue.hi) - (1 : Rat)) = N3.frac (-2044406855199) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (84067708776148802500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (184866846639724181282336276480000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (19762639350766648927 : Int) * (-2044406855199 : Int) * (184866846639724181282336276480000 : Int) = (-40402875365532851802539757721473 : Int) * 84067708776148802500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P01LogValue.hi) - (1 : Rat))) = N3.frac (-40402875365532851802539757721473) (184866846639724181282336276480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (35199827931000000 : Int) * (242894603775 : Int) * (577708895749138066507300864 : Int) = (133591379035131609992578125 : Int) * 33627083510459521 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G016082Y * q11EdgeS005G016082P01AtanValue.hi) = N3.frac (133591379035131609992578125) (577708895749138066507300864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (184866846639724181282336276480000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (184866846639724181282336276480000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-40402875365532851802539757721473 : Int) * 577708895749138066507300864 + (133591379035131609992578125 : Int) * 184866846639724181282336276480000) * (184866846639724181282336276480000 : Int) = (2346365925709263395085242278527 : Int) * 184866846639724181282336276480000 * 577708895749138066507300864 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P01AtanValue.hi)) = N3.frac (2346365925709263395085242278527) (184866846639724181282336276480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (184866846639724181282336276480000 : Nat) := by decide +kernel
  have hInt79 : (13955215144 : Int) * 184866846639724181282336276480000 ≤ (2346365925317739837073708980673 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (2346365925317739837073708980673 : Int) * 1099511627776 < ((13955215144 : Int)+1) * 184866846639724181282336276480000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P01AtanValue.lo))) = N3.frac (13955215144) 1099511627776 := root129_rdn_cert (13955215144 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (184866846639724181282336276480000 : Nat) := by decide +kernel
  have hInt83 : ((13955215147 : Int)-1) * 184866846639724181282336276480000 < (2346365925709263395085242278527 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (2346365925709263395085242278527 : Int) * 1099511627776 ≤ (13955215147 : Int) * 184866846639724181282336276480000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P01AtanValue.hi))) = N3.frac (13955215147) 1099511627776 := root129_rup_cert (13955215147 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G016082P01.g.lo = N3.frac (1744401893) (137438953472) := by simp only [q11EdgeS005G016082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (13955215144 : Int) * 137438953472 = (1744401893 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P01AtanValue.lo))) = q11EdgeS005G016082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G016082P01.g.hi = N3.frac (13955215147) (1099511627776) := by simp only [q11EdgeS005G016082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (13955215147 : Int) * 1099511627776 = (13955215147 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P01AtanValue.hi))) = q11EdgeS005G016082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G016082P01.l.lo = N3.frac (154616400351) (2199023255552) := by simp only [q11EdgeS005G016082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (154616400351 : Int) * 2199023255552 = (154616400351 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P01LogValue.lo) = q11EdgeS005G016082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G016082P01.l.hi = N3.frac (154616400353) (2199023255552) := by simp only [q11EdgeS005G016082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (154616400353 : Int) * 2199023255552 = (154616400353 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P01LogValue.hi) = q11EdgeS005G016082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G016082P01.a.lo = N3.frac (242894603773) (1099511627776) := by simp only [q11EdgeS005G016082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (242894603773 : Int) * 1099511627776 = (242894603773 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G016082P01AtanValue.lo = q11EdgeS005G016082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G016082P01.a.hi = N3.frac (242894603775) (1099511627776) := by simp only [q11EdgeS005G016082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (242894603775 : Int) * 1099511627776 = (242894603775 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G016082P01AtanValue.hi = q11EdgeS005G016082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G016082P01_exact : edge (q11EdgeS005G016082X - pinnedEdge 1) q11EdgeS005G016082Y = q11EdgeS005G016082P01 := by
  rw [q11EdgeS005G016082P01U_exact]
  exact q11EdgeS005G016082P01AtU_exact

end Li2Lean.P0.Q11Data
end
