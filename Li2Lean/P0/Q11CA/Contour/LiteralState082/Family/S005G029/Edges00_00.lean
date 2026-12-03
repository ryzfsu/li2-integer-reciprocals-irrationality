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

def q11EdgeS005G029082P00U : Rat := ((-450555727088058489 : Rat) / 1924364635402445000)
def q11EdgeS005G029082P00LogArgument : Rat := ((1382506473776094270130087303484963121 : Rat) / 3703179249987585076227111978025000000)
def q11EdgeS005G029082P00AtanArgument : Rat := ((-50061747454228721 : Rat) / 120672294250000000)
theorem q11EdgeS005G029082P00U_exact : q11EdgeS005G029082X - pinnedEdge 0 = q11EdgeS005G029082P00U := by
  have hBridge1 : q11EdgeS005G029082X = N3.frac (30535431762552761) (1924364635402445000) := by simp only [q11EdgeS005G029082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((30535431762552761 : Int) * 32 - (8 : Int) * 1924364635402445000) * (1924364635402445000 : Int) = (-450555727088058489 : Int) * 1924364635402445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G029082X - pinnedEdge 0) = N3.frac (-450555727088058489) (1924364635402445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G029082P00U = N3.frac (-450555727088058489) (1924364635402445000) := by simp only [q11EdgeS005G029082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-450555727088058489 : Int) * 1924364635402445000 = (-450555727088058489 : Int) * 1924364635402445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G029082X - pinnedEdge 0) = q11EdgeS005G029082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G029082P00LogArgument_exact : q11EdgeS005G029082P00U ^ 2 + q11EdgeS005G029082Y ^ 2 = q11EdgeS005G029082P00LogArgument := by
  have hBridge1 : q11EdgeS005G029082P00U = N3.frac (-450555727088058489) (1924364635402445000) := by simp only [q11EdgeS005G029082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-450555727088058489 : Int) * (-450555727088058489 : Int) * (3703179249987585076227111978025000000 : Int) = (203000463211849042067587303484963121 : Int) * 1924364635402445000 * 1924364635402445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P00U * q11EdgeS005G029082P00U) = N3.frac (203000463211849042067587303484963121) (3703179249987585076227111978025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P00U ^ 2) = (q11EdgeS005G029082P00U * q11EdgeS005G029082P00U) := pow_two q11EdgeS005G029082P00U
  have hBridge8 : (q11EdgeS005G029082P00U ^ 2) = N3.frac (203000463211849042067587303484963121) (3703179249987585076227111978025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((203000463211849042067587303484963121 : Int) * 148127169999503403049084479121 + (47180240422569809122500000000 : Int) * 3703179249987585076227111978025000000) * (3703179249987585076227111978025000000 : Int) = (1382506473776094270130087303484963121 : Int) * 3703179249987585076227111978025000000 * 148127169999503403049084479121 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G029082P00U ^ 2) + (q11EdgeS005G029082Y ^ 2)) = N3.frac (1382506473776094270130087303484963121) (3703179249987585076227111978025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G029082P00LogArgument = N3.frac (1382506473776094270130087303484963121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1382506473776094270130087303484963121 : Int) * 3703179249987585076227111978025000000 = (1382506473776094270130087303484963121 : Int) * 3703179249987585076227111978025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G029082P00U ^ 2) + (q11EdgeS005G029082Y ^ 2)) = q11EdgeS005G029082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G029082P00AtanArgument_exact : q11EdgeS005G029082P00U / q11EdgeS005G029082Y = q11EdgeS005G029082P00AtanArgument := by
  have hBridge1 : q11EdgeS005G029082P00U = N3.frac (-450555727088058489) (1924364635402445000) := by simp only [q11EdgeS005G029082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082Y = N3.frac (217210129650000) (384872927080489) := by simp only [q11EdgeS005G029082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (120672294250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (217210129650000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-450555727088058489 : Int) * 384872927080489 * (120672294250000000 : Int) = (-50061747454228721 : Int) * 1924364635402445000 * (217210129650000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P00U / q11EdgeS005G029082Y) = N3.frac (-50061747454228721) (120672294250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G029082P00AtanArgument = N3.frac (-50061747454228721) (120672294250000000) := by simp only [q11EdgeS005G029082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (120672294250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (120672294250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-50061747454228721 : Int) * 120672294250000000 = (-50061747454228721 : Int) * 120672294250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G029082P00U / q11EdgeS005G029082Y) = q11EdgeS005G029082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G029082P00LogK : Int := -1
def q11EdgeS005G029082P00LogDown : Rat := ((820960499493 : Rat) / 1099511627776)
def q11EdgeS005G029082P00LogUp : Rat := ((410480249747 : Rat) / 549755813888)
def q11EdgeS005G029082P00LogY : Rat := ((-278551128283 : Rat) / 1920472127269)
theorem q11EdgeS005G029082P00LogK_exact : logRed q11EdgeS005G029082P00LogArgument = q11EdgeS005G029082P00LogK := by
  have hBridge1 : q11EdgeS005G029082P00LogArgument = N3.frac (1382506473776094270130087303484963121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3703179249987585076227111978025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (931397658821546982738822143216003281 : Int) * 1382506473776094270130087303484963121 + (-347718326890334443912430411943925412 : Int) * 3703179249987585076227111978025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G029082P00LogArgument.num = (1382506473776094270130087303484963121 : Int) ∧ q11EdgeS005G029082P00LogArgument.den = (3703179249987585076227111978025000000 : Nat) := N3.canonical hInt2 (931397658821546982738822143216003281) (-347718326890334443912430411943925412) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 120 ≤ 1382506473776094270130087303484963121 := by decide +kernel
  have hInt6 : (1382506473776094270130087303484963121 : Nat) < 2 ^ (120 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1382506473776094270130087303484963121 = 120 := N3.log2 hInt5 hInt6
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
  have hInt22 : (1382506473776094270130087303484963121 : Int) * 2 * (1851589624993792538113555989012500000 : Int) = (1382506473776094270130087303484963121 : Int) * 3703179249987585076227111978025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G029082P00LogArgument / pow2z (-1 : Int)) = N3.frac (1382506473776094270130087303484963121) (1851589624993792538113555989012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt42 : (1382506473776094270130087303484963121 : Int) * 3 ≤ (4 : Int) * 1851589624993792538113555989012500000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G029082P00LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (1851589624993792538113555989012500000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 1851589624993792538113555989012500000 ≤ (1382506473776094270130087303484963121 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G029082P00LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (120 : Int) - 121 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G029082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G029082P00LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1382506473776094270130087303484963121 : Int) - (Nat.log2 3703179249987585076227111978025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G029082P00LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS005G029082P00LogDown_exact : rdn (q11EdgeS005G029082P00LogArgument / pow2z q11EdgeS005G029082P00LogK) = q11EdgeS005G029082P00LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G029082P00LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G029082P00LogK]
  have hBridge9 : pow2z q11EdgeS005G029082P00LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G029082P00LogArgument = N3.frac (1382506473776094270130087303484963121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1851589624993792538113555989012500000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1382506473776094270130087303484963121 : Int) * 2 * (1851589624993792538113555989012500000 : Int) = (1382506473776094270130087303484963121 : Int) * 3703179249987585076227111978025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G029082P00LogArgument / pow2z q11EdgeS005G029082P00LogK) = N3.frac (1382506473776094270130087303484963121) (1851589624993792538113555989012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (1851589624993792538113555989012500000 : Nat) := by decide +kernel
  have hInt18 : (820960499493 : Int) * 1851589624993792538113555989012500000 ≤ (1382506473776094270130087303484963121 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (1382506473776094270130087303484963121 : Int) * 1099511627776 < ((820960499493 : Int)+1) * 1851589624993792538113555989012500000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G029082P00LogArgument / pow2z q11EdgeS005G029082P00LogK)) = N3.frac (820960499493) 1099511627776 := root129_rdn_cert (820960499493 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G029082P00LogDown = N3.frac (820960499493) (1099511627776) := by simp only [q11EdgeS005G029082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (820960499493 : Int) * 1099511627776 = (820960499493 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G029082P00LogArgument / pow2z q11EdgeS005G029082P00LogK)) = q11EdgeS005G029082P00LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G029082P00LogUp_exact : rup (q11EdgeS005G029082P00LogArgument / pow2z q11EdgeS005G029082P00LogK) = q11EdgeS005G029082P00LogUp := by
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
  have hBridge15 : pow2z q11EdgeS005G029082P00LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G029082P00LogK]
  have hBridge16 : pow2z q11EdgeS005G029082P00LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G029082P00LogArgument = N3.frac (1382506473776094270130087303484963121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1851589624993792538113555989012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1382506473776094270130087303484963121 : Int) * 2 * (1851589624993792538113555989012500000 : Int) = (1382506473776094270130087303484963121 : Int) * 3703179249987585076227111978025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G029082P00LogArgument / pow2z q11EdgeS005G029082P00LogK) = N3.frac (1382506473776094270130087303484963121) (1851589624993792538113555989012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (1851589624993792538113555989012500000 : Nat) := by decide +kernel
  have hInt25 : ((820960499494 : Int)-1) * 1851589624993792538113555989012500000 < (1382506473776094270130087303484963121 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (1382506473776094270130087303484963121 : Int) * 1099511627776 ≤ (820960499494 : Int) * 1851589624993792538113555989012500000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G029082P00LogArgument / pow2z q11EdgeS005G029082P00LogK)) = N3.frac (820960499494) 1099511627776 := root129_rup_cert (820960499494 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G029082P00LogUp = N3.frac (410480249747) (549755813888) := by simp only [q11EdgeS005G029082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (820960499494 : Int) * 549755813888 = (410480249747 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G029082P00LogArgument / pow2z q11EdgeS005G029082P00LogK)) = q11EdgeS005G029082P00LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G029082P00LogY_exact : logCoordinate q11EdgeS005G029082P00LogDown = q11EdgeS005G029082P00LogY := by
  have hBridge1 : q11EdgeS005G029082P00LogDown = N3.frac (820960499493) (1099511627776) := by simp only [q11EdgeS005G029082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((820960499493 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-278551128283 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G029082P00LogDown - (1 : Rat)) = N3.frac (-278551128283) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((820960499493 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1920472127269 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G029082P00LogDown + (1 : Rat)) = N3.frac (1920472127269) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1920472127269 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1920472127269 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-278551128283 : Int) * 1099511627776 * (1920472127269 : Int) = (-278551128283 : Int) * 1099511627776 * (1920472127269 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G029082P00LogDown - (1 : Rat)) / (q11EdgeS005G029082P00LogDown + (1 : Rat))) = N3.frac (-278551128283) (1920472127269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G029082P00LogDown = ((q11EdgeS005G029082P00LogDown - (1 : Rat)) / (q11EdgeS005G029082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G029082P00LogDown = N3.frac (-278551128283) (1920472127269) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G029082P00LogY = N3.frac (-278551128283) (1920472127269) := by simp only [q11EdgeS005G029082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1920472127269 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1920472127269 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-278551128283 : Int) * 1920472127269 = (-278551128283 : Int) * 1920472127269 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G029082P00LogDown = q11EdgeS005G029082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G029082P00LogH0 : Rat := ((2381534832641650748158186011736872532561709968745457560682225523897692448397024641895038083144881587463926227516066292849782028 : Rat) / 2364739594779143375679553036425826867383747243586876502337319206501618243207815978538923915430342063737323485619748524167630465)
def q11EdgeS005G029082P00LogH1 : Rat := ((216459332595359607439053386199432070253728790032368630339906862119769776708660463119595759776437006467 : Rat) / 641161308178692836839611754072141374782482749681463615954369440481340991275283804489588141688628617065)
def q11EdgeS005G029082P00LogH2 : Rat := ((35299274772967748281503465977812573630026463698342604672791194676494722304608 : Rat) / 173840630914714558641339042877378668788310131935949917064295955882280473387665)
def q11EdgeS005G029082P00LogH3 : Rat := ((1369103197548619193915449205903905797566775830420735 : Rat) / 9426821166945240570244032429264582642646871218020453)
def q11EdgeS005G029082P00LogH4 : Rat := ((41268661687397890370134772 : Rat) / 365133105970094695206437739)
def q11EdgeS005G029082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G029082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G029082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G029082P00LogP1 : Rat := ((77590731067732322528089 : Rat) / 3688213191617118133398361)
def q11EdgeS005G029082P00LogP2 : Rat := ((6020321547625161839152054601167072664193991921 : Rat) / 13602916546818528961391100186528979282318717486321)
def q11EdgeS005G029082P00LogP3 : Rat := ((467121150143057981879663719411849880828728462722787818420111561568969 : Rat) / 50170456252442874066764514538926022738329042405757551822307635175261319881)
def q11EdgeS005G029082P00LogP4 : Rat := ((36244271536799823790609352374585217203534727887604811993778967569410635432109527953413270241 : Rat) / 185039338579709332421244373469593470355694877252947652512083532606447616529663435639130776822115041)
def q11EdgeS005G029082P00LogP5 : Rat := ((2812219525557700418110732212306548201622008154897429696977957396285301031573498860045014324415613297426490070299449 : Rat) / 682464529517790296011415017727511361438310892810065368639918962915329940319716011122344564337761057355648913598773022847801)
def q11EdgeS005G029082P00LogP6 : Rat := ((218202168910973318045080942629363473009984947191988312090131454984335380109712013562936082254697867778884134573865244203201630824943722961 : Rat) / 2517074680578284275487704945161424489396713979605117916488464477669093691986790757430352255267409413178737689609392751415010809363713116430205854161)
theorem q11EdgeS005G029082P00LogH6_exact : hsum (q11EdgeS005G029082P00LogY ^ 2) 6 0 = q11EdgeS005G029082P00LogH6 := by
  have hBridge1 : q11EdgeS005G029082P00LogY = N3.frac (-278551128283) (1920472127269) := by simp only [q11EdgeS005G029082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1920472127269 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1920472127269 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3688213191617118133398361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-278551128283 : Int) * (-278551128283 : Int) * (3688213191617118133398361 : Int) = (77590731067732322528089 : Int) * 1920472127269 * 1920472127269 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P00LogY * q11EdgeS005G029082P00LogY) = N3.frac (77590731067732322528089) (3688213191617118133398361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P00LogY ^ 2) = (q11EdgeS005G029082P00LogY * q11EdgeS005G029082P00LogY) := pow_two q11EdgeS005G029082P00LogY
  have hBridge8 : (q11EdgeS005G029082P00LogY ^ 2) = N3.frac (77590731067732322528089) (3688213191617118133398361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G029082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G029082P00LogH5_exact : hsum (q11EdgeS005G029082P00LogY ^ 2) 5 1 = q11EdgeS005G029082P00LogH5 := by
  have hBridge1 : q11EdgeS005G029082P00LogY = N3.frac (-278551128283) (1920472127269) := by simp only [q11EdgeS005G029082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1920472127269 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1920472127269 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3688213191617118133398361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-278551128283 : Int) * (-278551128283 : Int) * (3688213191617118133398361 : Int) = (77590731067732322528089 : Int) * 1920472127269 * 1920472127269 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P00LogY * q11EdgeS005G029082P00LogY) = N3.frac (77590731067732322528089) (3688213191617118133398361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P00LogY ^ 2) = (q11EdgeS005G029082P00LogY * q11EdgeS005G029082P00LogY) := pow_two q11EdgeS005G029082P00LogY
  have hBridge8 : (q11EdgeS005G029082P00LogY ^ 2) = N3.frac (77590731067732322528089) (3688213191617118133398361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3688213191617118133398361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (77590731067732322528089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3688213191617118133398361 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P00LogY ^ 2) * q11EdgeS005G029082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G029082P00LogY ^ 2) * q11EdgeS005G029082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G029082P00LogY ^ 2) * q11EdgeS005G029082P00LogH6)) = q11EdgeS005G029082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P00LogY ^ 2) 5 0 q11EdgeS005G029082P00LogH6 q11EdgeS005G029082P00LogH5 q11EdgeS005G029082P00LogH6_exact hBridge32
theorem q11EdgeS005G029082P00LogH4_exact : hsum (q11EdgeS005G029082P00LogY ^ 2) 4 2 = q11EdgeS005G029082P00LogH4 := by
  have hBridge1 : q11EdgeS005G029082P00LogY = N3.frac (-278551128283) (1920472127269) := by simp only [q11EdgeS005G029082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1920472127269 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1920472127269 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3688213191617118133398361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-278551128283 : Int) * (-278551128283 : Int) * (3688213191617118133398361 : Int) = (77590731067732322528089 : Int) * 1920472127269 * 1920472127269 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P00LogY * q11EdgeS005G029082P00LogY) = N3.frac (77590731067732322528089) (3688213191617118133398361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P00LogY ^ 2) = (q11EdgeS005G029082P00LogY * q11EdgeS005G029082P00LogY) := pow_two q11EdgeS005G029082P00LogY
  have hBridge8 : (q11EdgeS005G029082P00LogY ^ 2) = N3.frac (77590731067732322528089) (3688213191617118133398361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P00LogH4 = N3.frac (41268661687397890370134772) (365133105970094695206437739) := by simp only [q11EdgeS005G029082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3688213191617118133398361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (40570345107788299467381971 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (77590731067732322528089 : Int) * (1 : Int) * (40570345107788299467381971 : Int) = (77590731067732322528089 : Int) * 3688213191617118133398361 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P00LogY ^ 2) * q11EdgeS005G029082P00LogH5) = N3.frac (77590731067732322528089) (40570345107788299467381971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (40570345107788299467381971 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (365133105970094695206437739 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 40570345107788299467381971 + (77590731067732322528089 : Int) * 9) * (365133105970094695206437739 : Int) = (41268661687397890370134772 : Int) * 9 * 40570345107788299467381971 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G029082P00LogY ^ 2) * q11EdgeS005G029082P00LogH5)) = N3.frac (41268661687397890370134772) (365133105970094695206437739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (365133105970094695206437739 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (365133105970094695206437739 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (41268661687397890370134772 : Int) * 365133105970094695206437739 = (41268661687397890370134772 : Int) * 365133105970094695206437739 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G029082P00LogY ^ 2) * q11EdgeS005G029082P00LogH5)) = q11EdgeS005G029082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P00LogY ^ 2) 4 1 q11EdgeS005G029082P00LogH5 q11EdgeS005G029082P00LogH4 q11EdgeS005G029082P00LogH5_exact hBridge32
theorem q11EdgeS005G029082P00LogH3_exact : hsum (q11EdgeS005G029082P00LogY ^ 2) 3 3 = q11EdgeS005G029082P00LogH3 := by
  have hBridge1 : q11EdgeS005G029082P00LogY = N3.frac (-278551128283) (1920472127269) := by simp only [q11EdgeS005G029082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1920472127269 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1920472127269 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3688213191617118133398361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-278551128283 : Int) * (-278551128283 : Int) * (3688213191617118133398361 : Int) = (77590731067732322528089 : Int) * 1920472127269 * 1920472127269 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P00LogY * q11EdgeS005G029082P00LogY) = N3.frac (77590731067732322528089) (3688213191617118133398361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P00LogY ^ 2) = (q11EdgeS005G029082P00LogY * q11EdgeS005G029082P00LogY) := pow_two q11EdgeS005G029082P00LogY
  have hBridge8 : (q11EdgeS005G029082P00LogY ^ 2) = N3.frac (77590731067732322528089) (3688213191617118133398361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P00LogH3 = N3.frac (1369103197548619193915449205903905797566775830420735) (9426821166945240570244032429264582642646871218020453) := by simp only [q11EdgeS005G029082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P00LogH4 = N3.frac (41268661687397890370134772) (365133105970094695206437739) := by simp only [q11EdgeS005G029082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3688213191617118133398361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (365133105970094695206437739 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1346688738135034367177718918466368948949553031145779 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (77590731067732322528089 : Int) * (41268661687397890370134772 : Int) * (1346688738135034367177718918466368948949553031145779 : Int) = (3202065630512118105390041062505264088174685610708 : Int) * 3688213191617118133398361 * 365133105970094695206437739 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P00LogY ^ 2) * q11EdgeS005G029082P00LogH4) = N3.frac (3202065630512118105390041062505264088174685610708) (1346688738135034367177718918466368948949553031145779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1346688738135034367177718918466368948949553031145779 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9426821166945240570244032429264582642646871218020453 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1346688738135034367177718918466368948949553031145779 + (3202065630512118105390041062505264088174685610708 : Int) * 7) * (9426821166945240570244032429264582642646871218020453 : Int) = (1369103197548619193915449205903905797566775830420735 : Int) * 7 * 1346688738135034367177718918466368948949553031145779 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G029082P00LogY ^ 2) * q11EdgeS005G029082P00LogH4)) = N3.frac (1369103197548619193915449205903905797566775830420735) (9426821166945240570244032429264582642646871218020453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9426821166945240570244032429264582642646871218020453 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9426821166945240570244032429264582642646871218020453 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1369103197548619193915449205903905797566775830420735 : Int) * 9426821166945240570244032429264582642646871218020453 = (1369103197548619193915449205903905797566775830420735 : Int) * 9426821166945240570244032429264582642646871218020453 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G029082P00LogY ^ 2) * q11EdgeS005G029082P00LogH4)) = q11EdgeS005G029082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P00LogY ^ 2) 3 2 q11EdgeS005G029082P00LogH4 q11EdgeS005G029082P00LogH3 q11EdgeS005G029082P00LogH4_exact hBridge32
theorem q11EdgeS005G029082P00LogH2_exact : hsum (q11EdgeS005G029082P00LogY ^ 2) 2 4 = q11EdgeS005G029082P00LogH2 := by
  have hBridge1 : q11EdgeS005G029082P00LogY = N3.frac (-278551128283) (1920472127269) := by simp only [q11EdgeS005G029082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1920472127269 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1920472127269 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3688213191617118133398361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-278551128283 : Int) * (-278551128283 : Int) * (3688213191617118133398361 : Int) = (77590731067732322528089 : Int) * 1920472127269 * 1920472127269 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P00LogY * q11EdgeS005G029082P00LogY) = N3.frac (77590731067732322528089) (3688213191617118133398361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P00LogY ^ 2) = (q11EdgeS005G029082P00LogY * q11EdgeS005G029082P00LogY) := pow_two q11EdgeS005G029082P00LogY
  have hBridge8 : (q11EdgeS005G029082P00LogY ^ 2) = N3.frac (77590731067732322528089) (3688213191617118133398361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P00LogH2 = N3.frac (35299274772967748281503465977812573630026463698342604672791194676494722304608) (173840630914714558641339042877378668788310131935949917064295955882280473387665) := by simp only [q11EdgeS005G029082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P00LogH3 = N3.frac (1369103197548619193915449205903905797566775830420735) (9426821166945240570244032429264582642646871218020453) := by simp only [q11EdgeS005G029082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3688213191617118133398361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9426821166945240570244032429264582642646871218020453 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (34768126182942911728267808575475733757662026387189983412859191176456094677533 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (77590731067732322528089 : Int) * (1369103197548619193915449205903905797566775830420735 : Int) * (34768126182942911728267808575475733757662026387189983412859191176456094677533 : Int) = (106229718004967310647131480467367974472887462230524251986400700007725525415 : Int) * 3688213191617118133398361 * 9426821166945240570244032429264582642646871218020453 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P00LogY ^ 2) * q11EdgeS005G029082P00LogH3) = N3.frac (106229718004967310647131480467367974472887462230524251986400700007725525415) (34768126182942911728267808575475733757662026387189983412859191176456094677533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (34768126182942911728267808575475733757662026387189983412859191176456094677533 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (173840630914714558641339042877378668788310131935949917064295955882280473387665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 34768126182942911728267808575475733757662026387189983412859191176456094677533 + (106229718004967310647131480467367974472887462230524251986400700007725525415 : Int) * 5) * (173840630914714558641339042877378668788310131935949917064295955882280473387665 : Int) = (35299274772967748281503465977812573630026463698342604672791194676494722304608 : Int) * 5 * 34768126182942911728267808575475733757662026387189983412859191176456094677533 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G029082P00LogY ^ 2) * q11EdgeS005G029082P00LogH3)) = N3.frac (35299274772967748281503465977812573630026463698342604672791194676494722304608) (173840630914714558641339042877378668788310131935949917064295955882280473387665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (173840630914714558641339042877378668788310131935949917064295955882280473387665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (173840630914714558641339042877378668788310131935949917064295955882280473387665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (35299274772967748281503465977812573630026463698342604672791194676494722304608 : Int) * 173840630914714558641339042877378668788310131935949917064295955882280473387665 = (35299274772967748281503465977812573630026463698342604672791194676494722304608 : Int) * 173840630914714558641339042877378668788310131935949917064295955882280473387665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G029082P00LogY ^ 2) * q11EdgeS005G029082P00LogH3)) = q11EdgeS005G029082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P00LogY ^ 2) 2 3 q11EdgeS005G029082P00LogH3 q11EdgeS005G029082P00LogH2 q11EdgeS005G029082P00LogH3_exact hBridge32
theorem q11EdgeS005G029082P00LogH1_exact : hsum (q11EdgeS005G029082P00LogY ^ 2) 1 5 = q11EdgeS005G029082P00LogH1 := by
  have hBridge1 : q11EdgeS005G029082P00LogY = N3.frac (-278551128283) (1920472127269) := by simp only [q11EdgeS005G029082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1920472127269 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1920472127269 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3688213191617118133398361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-278551128283 : Int) * (-278551128283 : Int) * (3688213191617118133398361 : Int) = (77590731067732322528089 : Int) * 1920472127269 * 1920472127269 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P00LogY * q11EdgeS005G029082P00LogY) = N3.frac (77590731067732322528089) (3688213191617118133398361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P00LogY ^ 2) = (q11EdgeS005G029082P00LogY * q11EdgeS005G029082P00LogY) := pow_two q11EdgeS005G029082P00LogY
  have hBridge8 : (q11EdgeS005G029082P00LogY ^ 2) = N3.frac (77590731067732322528089) (3688213191617118133398361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P00LogH1 = N3.frac (216459332595359607439053386199432070253728790032368630339906862119769776708660463119595759776437006467) (641161308178692836839611754072141374782482749681463615954369440481340991275283804489588141688628617065) := by simp only [q11EdgeS005G029082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P00LogH2 = N3.frac (35299274772967748281503465977812573630026463698342604672791194676494722304608) (173840630914714558641339042877378668788310131935949917064295955882280473387665) := by simp only [q11EdgeS005G029082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3688213191617118133398361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (173840630914714558641339042877378668788310131935949917064295955882280473387665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (641161308178692836839611754072141374782482749681463615954369440481340991275283804489588141688628617065 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (77590731067732322528089 : Int) * (35299274772967748281503465977812573630026463698342604672791194676494722304608 : Int) * (641161308178692836839611754072141374782482749681463615954369440481340991275283804489588141688628617065 : Int) = (2738896535795328492516134842051611992901206805214091688450381959322779616899194956399712546894134112 : Int) * 3688213191617118133398361 * 173840630914714558641339042877378668788310131935949917064295955882280473387665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P00LogY ^ 2) * q11EdgeS005G029082P00LogH2) = N3.frac (2738896535795328492516134842051611992901206805214091688450381959322779616899194956399712546894134112) (641161308178692836839611754072141374782482749681463615954369440481340991275283804489588141688628617065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (641161308178692836839611754072141374782482749681463615954369440481340991275283804489588141688628617065 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (641161308178692836839611754072141374782482749681463615954369440481340991275283804489588141688628617065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 641161308178692836839611754072141374782482749681463615954369440481340991275283804489588141688628617065 + (2738896535795328492516134842051611992901206805214091688450381959322779616899194956399712546894134112 : Int) * 3) * (641161308178692836839611754072141374782482749681463615954369440481340991275283804489588141688628617065 : Int) = (216459332595359607439053386199432070253728790032368630339906862119769776708660463119595759776437006467 : Int) * 3 * 641161308178692836839611754072141374782482749681463615954369440481340991275283804489588141688628617065 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G029082P00LogY ^ 2) * q11EdgeS005G029082P00LogH2)) = N3.frac (216459332595359607439053386199432070253728790032368630339906862119769776708660463119595759776437006467) (641161308178692836839611754072141374782482749681463615954369440481340991275283804489588141688628617065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (641161308178692836839611754072141374782482749681463615954369440481340991275283804489588141688628617065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (641161308178692836839611754072141374782482749681463615954369440481340991275283804489588141688628617065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (216459332595359607439053386199432070253728790032368630339906862119769776708660463119595759776437006467 : Int) * 641161308178692836839611754072141374782482749681463615954369440481340991275283804489588141688628617065 = (216459332595359607439053386199432070253728790032368630339906862119769776708660463119595759776437006467 : Int) * 641161308178692836839611754072141374782482749681463615954369440481340991275283804489588141688628617065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G029082P00LogY ^ 2) * q11EdgeS005G029082P00LogH2)) = q11EdgeS005G029082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P00LogY ^ 2) 1 4 q11EdgeS005G029082P00LogH2 q11EdgeS005G029082P00LogH1 q11EdgeS005G029082P00LogH2_exact hBridge32
theorem q11EdgeS005G029082P00LogH0_exact : hsum (q11EdgeS005G029082P00LogY ^ 2) 0 6 = q11EdgeS005G029082P00LogH0 := by
  have hBridge1 : q11EdgeS005G029082P00LogY = N3.frac (-278551128283) (1920472127269) := by simp only [q11EdgeS005G029082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1920472127269 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1920472127269 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3688213191617118133398361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-278551128283 : Int) * (-278551128283 : Int) * (3688213191617118133398361 : Int) = (77590731067732322528089 : Int) * 1920472127269 * 1920472127269 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082P00LogY * q11EdgeS005G029082P00LogY) = N3.frac (77590731067732322528089) (3688213191617118133398361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P00LogY ^ 2) = (q11EdgeS005G029082P00LogY * q11EdgeS005G029082P00LogY) := pow_two q11EdgeS005G029082P00LogY
  have hBridge8 : (q11EdgeS005G029082P00LogY ^ 2) = N3.frac (77590731067732322528089) (3688213191617118133398361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082P00LogH0 = N3.frac (2381534832641650748158186011736872532561709968745457560682225523897692448397024641895038083144881587463926227516066292849782028) (2364739594779143375679553036425826867383747243586876502337319206501618243207815978538923915430342063737323485619748524167630465) := by simp only [q11EdgeS005G029082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082P00LogH1 = N3.frac (216459332595359607439053386199432070253728790032368630339906862119769776708660463119595759776437006467) (641161308178692836839611754072141374782482749681463615954369440481340991275283804489588141688628617065) := by simp only [q11EdgeS005G029082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3688213191617118133398361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (641161308178692836839611754072141374782482749681463615954369440481340991275283804489588141688628617065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2364739594779143375679553036425826867383747243586876502337319206501618243207815978538923915430342063737323485619748524167630465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (77590731067732322528089 : Int) * (216459332595359607439053386199432070253728790032368630339906862119769776708660463119595759776437006467 : Int) * (2364739594779143375679553036425826867383747243586876502337319206501618243207815978538923915430342063737323485619748524167630465 : Int) = (16795237862507372478632975311045665177962725158581058344906317396074205189208663356114167714539523726602741896317768682151563 : Int) * 3688213191617118133398361 * 641161308178692836839611754072141374782482749681463615954369440481340991275283804489588141688628617065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082P00LogY ^ 2) * q11EdgeS005G029082P00LogH1) = N3.frac (16795237862507372478632975311045665177962725158581058344906317396074205189208663356114167714539523726602741896317768682151563) (2364739594779143375679553036425826867383747243586876502337319206501618243207815978538923915430342063737323485619748524167630465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2364739594779143375679553036425826867383747243586876502337319206501618243207815978538923915430342063737323485619748524167630465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2364739594779143375679553036425826867383747243586876502337319206501618243207815978538923915430342063737323485619748524167630465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2364739594779143375679553036425826867383747243586876502337319206501618243207815978538923915430342063737323485619748524167630465 + (16795237862507372478632975311045665177962725158581058344906317396074205189208663356114167714539523726602741896317768682151563 : Int) * 1) * (2364739594779143375679553036425826867383747243586876502337319206501618243207815978538923915430342063737323485619748524167630465 : Int) = (2381534832641650748158186011736872532561709968745457560682225523897692448397024641895038083144881587463926227516066292849782028 : Int) * 1 * 2364739594779143375679553036425826867383747243586876502337319206501618243207815978538923915430342063737323485619748524167630465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G029082P00LogY ^ 2) * q11EdgeS005G029082P00LogH1)) = N3.frac (2381534832641650748158186011736872532561709968745457560682225523897692448397024641895038083144881587463926227516066292849782028) (2364739594779143375679553036425826867383747243586876502337319206501618243207815978538923915430342063737323485619748524167630465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2364739594779143375679553036425826867383747243586876502337319206501618243207815978538923915430342063737323485619748524167630465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2364739594779143375679553036425826867383747243586876502337319206501618243207815978538923915430342063737323485619748524167630465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2381534832641650748158186011736872532561709968745457560682225523897692448397024641895038083144881587463926227516066292849782028 : Int) * 2364739594779143375679553036425826867383747243586876502337319206501618243207815978538923915430342063737323485619748524167630465 = (2381534832641650748158186011736872532561709968745457560682225523897692448397024641895038083144881587463926227516066292849782028 : Int) * 2364739594779143375679553036425826867383747243586876502337319206501618243207815978538923915430342063737323485619748524167630465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G029082P00LogY ^ 2) * q11EdgeS005G029082P00LogH1)) = q11EdgeS005G029082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082P00LogY ^ 2) 0 5 q11EdgeS005G029082P00LogH1 q11EdgeS005G029082P00LogH0 q11EdgeS005G029082P00LogH1_exact hBridge32
theorem q11EdgeS005G029082P00LogP0_exact : (q11EdgeS005G029082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G029082P00LogP0 := by
  have hBridge1 : q11EdgeS005G029082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G029082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G029082P00LogP1_exact : (q11EdgeS005G029082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G029082P00LogP1 := by
  have hBridge1 : q11EdgeS005G029082P00LogP1 = N3.frac (77590731067732322528089) (3688213191617118133398361) := by simp only [q11EdgeS005G029082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P00LogY = N3.frac (-278551128283) (1920472127269) := by simp only [q11EdgeS005G029082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1920472127269 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1920472127269 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3688213191617118133398361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-278551128283 : Int) * (-278551128283 : Int) * (3688213191617118133398361 : Int) = (77590731067732322528089 : Int) * 1920472127269 * 1920472127269 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P00LogY * q11EdgeS005G029082P00LogY) = N3.frac (77590731067732322528089) (3688213191617118133398361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P00LogY ^ 2) = (q11EdgeS005G029082P00LogY * q11EdgeS005G029082P00LogY) := pow_two q11EdgeS005G029082P00LogY
  have hBridge10 : (q11EdgeS005G029082P00LogY ^ 2) = N3.frac (77590731067732322528089) (3688213191617118133398361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3688213191617118133398361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3688213191617118133398361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (77590731067732322528089 : Int) * (3688213191617118133398361 : Int) = (77590731067732322528089 : Int) * 1 * 3688213191617118133398361 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P00LogP0 * (q11EdgeS005G029082P00LogY ^ 2)) = N3.frac (77590731067732322528089) (3688213191617118133398361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3688213191617118133398361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3688213191617118133398361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (77590731067732322528089 : Int) * 3688213191617118133398361 = (77590731067732322528089 : Int) * 3688213191617118133398361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P00LogP0 * (q11EdgeS005G029082P00LogY ^ 2)) = q11EdgeS005G029082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P00LogY ^ 2) 0 q11EdgeS005G029082P00LogP0 q11EdgeS005G029082P00LogP1 q11EdgeS005G029082P00LogP0_exact hBridge19
theorem q11EdgeS005G029082P00LogP2_exact : (q11EdgeS005G029082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G029082P00LogP2 := by
  have hBridge1 : q11EdgeS005G029082P00LogP2 = N3.frac (6020321547625161839152054601167072664193991921) (13602916546818528961391100186528979282318717486321) := by simp only [q11EdgeS005G029082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P00LogP1 = N3.frac (77590731067732322528089) (3688213191617118133398361) := by simp only [q11EdgeS005G029082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P00LogY = N3.frac (-278551128283) (1920472127269) := by simp only [q11EdgeS005G029082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1920472127269 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1920472127269 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3688213191617118133398361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-278551128283 : Int) * (-278551128283 : Int) * (3688213191617118133398361 : Int) = (77590731067732322528089 : Int) * 1920472127269 * 1920472127269 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P00LogY * q11EdgeS005G029082P00LogY) = N3.frac (77590731067732322528089) (3688213191617118133398361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P00LogY ^ 2) = (q11EdgeS005G029082P00LogY * q11EdgeS005G029082P00LogY) := pow_two q11EdgeS005G029082P00LogY
  have hBridge10 : (q11EdgeS005G029082P00LogY ^ 2) = N3.frac (77590731067732322528089) (3688213191617118133398361) := hBridge9.trans hBridge8
  have hInt11 : (3688213191617118133398361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3688213191617118133398361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13602916546818528961391100186528979282318717486321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (77590731067732322528089 : Int) * (77590731067732322528089 : Int) * (13602916546818528961391100186528979282318717486321 : Int) = (6020321547625161839152054601167072664193991921 : Int) * 3688213191617118133398361 * 3688213191617118133398361 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P00LogP1 * (q11EdgeS005G029082P00LogY ^ 2)) = N3.frac (6020321547625161839152054601167072664193991921) (13602916546818528961391100186528979282318717486321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13602916546818528961391100186528979282318717486321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13602916546818528961391100186528979282318717486321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6020321547625161839152054601167072664193991921 : Int) * 13602916546818528961391100186528979282318717486321 = (6020321547625161839152054601167072664193991921 : Int) * 13602916546818528961391100186528979282318717486321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P00LogP1 * (q11EdgeS005G029082P00LogY ^ 2)) = q11EdgeS005G029082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P00LogY ^ 2) 1 q11EdgeS005G029082P00LogP1 q11EdgeS005G029082P00LogP2 q11EdgeS005G029082P00LogP1_exact hBridge19
theorem q11EdgeS005G029082P00LogP3_exact : (q11EdgeS005G029082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G029082P00LogP3 := by
  have hBridge1 : q11EdgeS005G029082P00LogP3 = N3.frac (467121150143057981879663719411849880828728462722787818420111561568969) (50170456252442874066764514538926022738329042405757551822307635175261319881) := by simp only [q11EdgeS005G029082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P00LogP2 = N3.frac (6020321547625161839152054601167072664193991921) (13602916546818528961391100186528979282318717486321) := by simp only [q11EdgeS005G029082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P00LogY = N3.frac (-278551128283) (1920472127269) := by simp only [q11EdgeS005G029082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1920472127269 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1920472127269 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3688213191617118133398361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-278551128283 : Int) * (-278551128283 : Int) * (3688213191617118133398361 : Int) = (77590731067732322528089 : Int) * 1920472127269 * 1920472127269 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P00LogY * q11EdgeS005G029082P00LogY) = N3.frac (77590731067732322528089) (3688213191617118133398361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P00LogY ^ 2) = (q11EdgeS005G029082P00LogY * q11EdgeS005G029082P00LogY) := pow_two q11EdgeS005G029082P00LogY
  have hBridge10 : (q11EdgeS005G029082P00LogY ^ 2) = N3.frac (77590731067732322528089) (3688213191617118133398361) := hBridge9.trans hBridge8
  have hInt11 : (13602916546818528961391100186528979282318717486321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3688213191617118133398361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (50170456252442874066764514538926022738329042405757551822307635175261319881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6020321547625161839152054601167072664193991921 : Int) * (77590731067732322528089 : Int) * (50170456252442874066764514538926022738329042405757551822307635175261319881 : Int) = (467121150143057981879663719411849880828728462722787818420111561568969 : Int) * 13602916546818528961391100186528979282318717486321 * 3688213191617118133398361 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P00LogP2 * (q11EdgeS005G029082P00LogY ^ 2)) = N3.frac (467121150143057981879663719411849880828728462722787818420111561568969) (50170456252442874066764514538926022738329042405757551822307635175261319881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50170456252442874066764514538926022738329042405757551822307635175261319881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (50170456252442874066764514538926022738329042405757551822307635175261319881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (467121150143057981879663719411849880828728462722787818420111561568969 : Int) * 50170456252442874066764514538926022738329042405757551822307635175261319881 = (467121150143057981879663719411849880828728462722787818420111561568969 : Int) * 50170456252442874066764514538926022738329042405757551822307635175261319881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P00LogP2 * (q11EdgeS005G029082P00LogY ^ 2)) = q11EdgeS005G029082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P00LogY ^ 2) 2 q11EdgeS005G029082P00LogP2 q11EdgeS005G029082P00LogP3 q11EdgeS005G029082P00LogP2_exact hBridge19
theorem q11EdgeS005G029082P00LogP4_exact : (q11EdgeS005G029082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G029082P00LogP4 := by
  have hBridge1 : q11EdgeS005G029082P00LogP4 = N3.frac (36244271536799823790609352374585217203534727887604811993778967569410635432109527953413270241) (185039338579709332421244373469593470355694877252947652512083532606447616529663435639130776822115041) := by simp only [q11EdgeS005G029082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P00LogP3 = N3.frac (467121150143057981879663719411849880828728462722787818420111561568969) (50170456252442874066764514538926022738329042405757551822307635175261319881) := by simp only [q11EdgeS005G029082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P00LogY = N3.frac (-278551128283) (1920472127269) := by simp only [q11EdgeS005G029082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1920472127269 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1920472127269 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3688213191617118133398361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-278551128283 : Int) * (-278551128283 : Int) * (3688213191617118133398361 : Int) = (77590731067732322528089 : Int) * 1920472127269 * 1920472127269 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P00LogY * q11EdgeS005G029082P00LogY) = N3.frac (77590731067732322528089) (3688213191617118133398361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P00LogY ^ 2) = (q11EdgeS005G029082P00LogY * q11EdgeS005G029082P00LogY) := pow_two q11EdgeS005G029082P00LogY
  have hBridge10 : (q11EdgeS005G029082P00LogY ^ 2) = N3.frac (77590731067732322528089) (3688213191617118133398361) := hBridge9.trans hBridge8
  have hInt11 : (50170456252442874066764514538926022738329042405757551822307635175261319881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3688213191617118133398361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (185039338579709332421244373469593470355694877252947652512083532606447616529663435639130776822115041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (467121150143057981879663719411849880828728462722787818420111561568969 : Int) * (77590731067732322528089 : Int) * (185039338579709332421244373469593470355694877252947652512083532606447616529663435639130776822115041 : Int) = (36244271536799823790609352374585217203534727887604811993778967569410635432109527953413270241 : Int) * 50170456252442874066764514538926022738329042405757551822307635175261319881 * 3688213191617118133398361 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P00LogP3 * (q11EdgeS005G029082P00LogY ^ 2)) = N3.frac (36244271536799823790609352374585217203534727887604811993778967569410635432109527953413270241) (185039338579709332421244373469593470355694877252947652512083532606447616529663435639130776822115041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185039338579709332421244373469593470355694877252947652512083532606447616529663435639130776822115041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (185039338579709332421244373469593470355694877252947652512083532606447616529663435639130776822115041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (36244271536799823790609352374585217203534727887604811993778967569410635432109527953413270241 : Int) * 185039338579709332421244373469593470355694877252947652512083532606447616529663435639130776822115041 = (36244271536799823790609352374585217203534727887604811993778967569410635432109527953413270241 : Int) * 185039338579709332421244373469593470355694877252947652512083532606447616529663435639130776822115041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P00LogP3 * (q11EdgeS005G029082P00LogY ^ 2)) = q11EdgeS005G029082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P00LogY ^ 2) 3 q11EdgeS005G029082P00LogP3 q11EdgeS005G029082P00LogP4 q11EdgeS005G029082P00LogP3_exact hBridge19
theorem q11EdgeS005G029082P00LogP5_exact : (q11EdgeS005G029082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G029082P00LogP5 := by
  have hBridge1 : q11EdgeS005G029082P00LogP5 = N3.frac (2812219525557700418110732212306548201622008154897429696977957396285301031573498860045014324415613297426490070299449) (682464529517790296011415017727511361438310892810065368639918962915329940319716011122344564337761057355648913598773022847801) := by simp only [q11EdgeS005G029082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P00LogP4 = N3.frac (36244271536799823790609352374585217203534727887604811993778967569410635432109527953413270241) (185039338579709332421244373469593470355694877252947652512083532606447616529663435639130776822115041) := by simp only [q11EdgeS005G029082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P00LogY = N3.frac (-278551128283) (1920472127269) := by simp only [q11EdgeS005G029082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1920472127269 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1920472127269 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3688213191617118133398361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-278551128283 : Int) * (-278551128283 : Int) * (3688213191617118133398361 : Int) = (77590731067732322528089 : Int) * 1920472127269 * 1920472127269 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P00LogY * q11EdgeS005G029082P00LogY) = N3.frac (77590731067732322528089) (3688213191617118133398361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P00LogY ^ 2) = (q11EdgeS005G029082P00LogY * q11EdgeS005G029082P00LogY) := pow_two q11EdgeS005G029082P00LogY
  have hBridge10 : (q11EdgeS005G029082P00LogY ^ 2) = N3.frac (77590731067732322528089) (3688213191617118133398361) := hBridge9.trans hBridge8
  have hInt11 : (185039338579709332421244373469593470355694877252947652512083532606447616529663435639130776822115041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3688213191617118133398361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (682464529517790296011415017727511361438310892810065368639918962915329940319716011122344564337761057355648913598773022847801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (36244271536799823790609352374585217203534727887604811993778967569410635432109527953413270241 : Int) * (77590731067732322528089 : Int) * (682464529517790296011415017727511361438310892810065368639918962915329940319716011122344564337761057355648913598773022847801 : Int) = (2812219525557700418110732212306548201622008154897429696977957396285301031573498860045014324415613297426490070299449 : Int) * 185039338579709332421244373469593470355694877252947652512083532606447616529663435639130776822115041 * 3688213191617118133398361 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P00LogP4 * (q11EdgeS005G029082P00LogY ^ 2)) = N3.frac (2812219525557700418110732212306548201622008154897429696977957396285301031573498860045014324415613297426490070299449) (682464529517790296011415017727511361438310892810065368639918962915329940319716011122344564337761057355648913598773022847801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (682464529517790296011415017727511361438310892810065368639918962915329940319716011122344564337761057355648913598773022847801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (682464529517790296011415017727511361438310892810065368639918962915329940319716011122344564337761057355648913598773022847801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2812219525557700418110732212306548201622008154897429696977957396285301031573498860045014324415613297426490070299449 : Int) * 682464529517790296011415017727511361438310892810065368639918962915329940319716011122344564337761057355648913598773022847801 = (2812219525557700418110732212306548201622008154897429696977957396285301031573498860045014324415613297426490070299449 : Int) * 682464529517790296011415017727511361438310892810065368639918962915329940319716011122344564337761057355648913598773022847801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P00LogP4 * (q11EdgeS005G029082P00LogY ^ 2)) = q11EdgeS005G029082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P00LogY ^ 2) 4 q11EdgeS005G029082P00LogP4 q11EdgeS005G029082P00LogP5 q11EdgeS005G029082P00LogP4_exact hBridge19
theorem q11EdgeS005G029082P00LogP6_exact : (q11EdgeS005G029082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G029082P00LogP6 := by
  have hBridge1 : q11EdgeS005G029082P00LogP6 = N3.frac (218202168910973318045080942629363473009984947191988312090131454984335380109712013562936082254697867778884134573865244203201630824943722961) (2517074680578284275487704945161424489396713979605117916488464477669093691986790757430352255267409413178737689609392751415010809363713116430205854161) := by simp only [q11EdgeS005G029082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082P00LogP5 = N3.frac (2812219525557700418110732212306548201622008154897429696977957396285301031573498860045014324415613297426490070299449) (682464529517790296011415017727511361438310892810065368639918962915329940319716011122344564337761057355648913598773022847801) := by simp only [q11EdgeS005G029082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P00LogY = N3.frac (-278551128283) (1920472127269) := by simp only [q11EdgeS005G029082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1920472127269 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1920472127269 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3688213191617118133398361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-278551128283 : Int) * (-278551128283 : Int) * (3688213191617118133398361 : Int) = (77590731067732322528089 : Int) * 1920472127269 * 1920472127269 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082P00LogY * q11EdgeS005G029082P00LogY) = N3.frac (77590731067732322528089) (3688213191617118133398361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P00LogY ^ 2) = (q11EdgeS005G029082P00LogY * q11EdgeS005G029082P00LogY) := pow_two q11EdgeS005G029082P00LogY
  have hBridge10 : (q11EdgeS005G029082P00LogY ^ 2) = N3.frac (77590731067732322528089) (3688213191617118133398361) := hBridge9.trans hBridge8
  have hInt11 : (682464529517790296011415017727511361438310892810065368639918962915329940319716011122344564337761057355648913598773022847801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3688213191617118133398361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2517074680578284275487704945161424489396713979605117916488464477669093691986790757430352255267409413178737689609392751415010809363713116430205854161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2812219525557700418110732212306548201622008154897429696977957396285301031573498860045014324415613297426490070299449 : Int) * (77590731067732322528089 : Int) * (2517074680578284275487704945161424489396713979605117916488464477669093691986790757430352255267409413178737689609392751415010809363713116430205854161 : Int) = (218202168910973318045080942629363473009984947191988312090131454984335380109712013562936082254697867778884134573865244203201630824943722961 : Int) * 682464529517790296011415017727511361438310892810065368639918962915329940319716011122344564337761057355648913598773022847801 * 3688213191617118133398361 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082P00LogP5 * (q11EdgeS005G029082P00LogY ^ 2)) = N3.frac (218202168910973318045080942629363473009984947191988312090131454984335380109712013562936082254697867778884134573865244203201630824943722961) (2517074680578284275487704945161424489396713979605117916488464477669093691986790757430352255267409413178737689609392751415010809363713116430205854161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2517074680578284275487704945161424489396713979605117916488464477669093691986790757430352255267409413178737689609392751415010809363713116430205854161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2517074680578284275487704945161424489396713979605117916488464477669093691986790757430352255267409413178737689609392751415010809363713116430205854161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (218202168910973318045080942629363473009984947191988312090131454984335380109712013562936082254697867778884134573865244203201630824943722961 : Int) * 2517074680578284275487704945161424489396713979605117916488464477669093691986790757430352255267409413178737689609392751415010809363713116430205854161 = (218202168910973318045080942629363473009984947191988312090131454984335380109712013562936082254697867778884134573865244203201630824943722961 : Int) * 2517074680578284275487704945161424489396713979605117916488464477669093691986790757430352255267409413178737689609392751415010809363713116430205854161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082P00LogP5 * (q11EdgeS005G029082P00LogY ^ 2)) = q11EdgeS005G029082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P00LogY ^ 2) 5 q11EdgeS005G029082P00LogP5 q11EdgeS005G029082P00LogP6 q11EdgeS005G029082P00LogP5_exact hBridge19
def q11EdgeS005G029082P00LogPositive : QI := ⟨((-541670868723 : Rat) / 549755813888), ((-1083341737387 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G029082P00LogPositive_exact : logPos q11EdgeS005G029082P00LogArgument q11EdgeS005G029082P00LogK = q11EdgeS005G029082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G029082P00LogArgument q11EdgeS005G029082P00LogK q11EdgeS005G029082P00LogDown q11EdgeS005G029082P00LogUp q11EdgeS005G029082P00LogY q11EdgeS005G029082P00LogH0 q11EdgeS005G029082P00LogP6 q11EdgeS005G029082P00LogPositive
    q11EdgeS005G029082P00LogDown_exact q11EdgeS005G029082P00LogUp_exact q11EdgeS005G029082P00LogY_exact q11EdgeS005G029082P00LogH0_exact q11EdgeS005G029082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P00LogDown = N3.frac (820960499493) (1099511627776) := by simp only [q11EdgeS005G029082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G029082P00LogUp = N3.frac (410480249747) (549755813888) := by simp only [q11EdgeS005G029082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G029082P00LogY = N3.frac (-278551128283) (1920472127269) := by simp only [q11EdgeS005G029082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G029082P00LogH0 = N3.frac (2381534832641650748158186011736872532561709968745457560682225523897692448397024641895038083144881587463926227516066292849782028) (2364739594779143375679553036425826867383747243586876502337319206501618243207815978538923915430342063737323485619748524167630465) := by simp only [q11EdgeS005G029082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G029082P00LogP6 = N3.frac (218202168910973318045080942629363473009984947191988312090131454984335380109712013562936082254697867778884134573865244203201630824943722961) (2517074680578284275487704945161424489396713979605117916488464477669093691986790757430352255267409413178737689609392751415010809363713116430205854161) := by simp only [q11EdgeS005G029082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (820960499493 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G029082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1920472127269 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-278551128283 : Int) * 1 < (0 : Int) * 1920472127269 := by decide +kernel
  have hBridge16 : q11EdgeS005G029082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G029082P00LogY) = N3.frac (278551128283) (1920472127269) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-278551128283) (1920472127269))
  have hInt18 : (1920472127269 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2364739594779143375679553036425826867383747243586876502337319206501618243207815978538923915430342063737323485619748524167630465 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4541416480022734524924860858331815968536759421447903834254941667116853883024252962752136062384647676733949218860552379045032536669641650085 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-278551128283 : Int) * (2381534832641650748158186011736872532561709968745457560682225523897692448397024641895038083144881587463926227516066292849782028 : Int) * (4541416480022734524924860858331815968536759421447903834254941667116853883024252962752136062384647676733949218860552379045032536669641650085 : Int) = (-663379214677597393319093797731893724458815968117855869559126858905163011361119968740016889319260331144508799235676026383131879330015897924 : Int) * 1920472127269 * 2364739594779143375679553036425826867383747243586876502337319206501618243207815978538923915430342063737323485619748524167630465 := by decide +kernel
  have hBridge22 : (q11EdgeS005G029082P00LogY * q11EdgeS005G029082P00LogH0) = N3.frac (-663379214677597393319093797731893724458815968117855869559126858905163011361119968740016889319260331144508799235676026383131879330015897924) (4541416480022734524924860858331815968536759421447903834254941667116853883024252962752136062384647676733949218860552379045032536669641650085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (4541416480022734524924860858331815968536759421447903834254941667116853883024252962752136062384647676733949218860552379045032536669641650085 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4541416480022734524924860858331815968536759421447903834254941667116853883024252962752136062384647676733949218860552379045032536669641650085 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-663379214677597393319093797731893724458815968117855869559126858905163011361119968740016889319260331144508799235676026383131879330015897924 : Int) * (4541416480022734524924860858331815968536759421447903834254941667116853883024252962752136062384647676733949218860552379045032536669641650085 : Int) = (-1326758429355194786638187595463787448917631936235711739118253717810326022722239937480033778638520662289017598471352052766263758660031795848 : Int) * 1 * 4541416480022734524924860858331815968536759421447903834254941667116853883024252962752136062384647676733949218860552379045032536669641650085 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G029082P00LogY * q11EdgeS005G029082P00LogH0)) = N3.frac (-1326758429355194786638187595463787448917631936235711739118253717810326022722239937480033778638520662289017598471352052766263758660031795848) (4541416480022734524924860858331815968536759421447903834254941667116853883024252962752136062384647676733949218860552379045032536669641650085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1920472127269 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2517074680578284275487704945161424489396713979605117916488464477669093691986790757430352255267409413178737689609392751415010809363713116430205854161 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4833971766305116281632085148488771877750019430870591485678186465928505309305141104970656363781413466174125334084296734993294718917359553047354912108152845216309 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (278551128283 : Int) * (218202168910973318045080942629363473009984947191988312090131454984335380109712013562936082254697867778884134573865244203201630824943722961 : Int) * (4833971766305116281632085148488771877750019430870591485678186465928505309305141104970656363781413466174125334084296734993294718917359553047354912108152845216309 : Int) = (60780460343949363121165500427470388093038725165174516950854846775675044220435957704155644542257785647082526848278173177201139587233706090765123605963 : Int) * 1920472127269 * 2517074680578284275487704945161424489396713979605117916488464477669093691986790757430352255267409413178737689609392751415010809363713116430205854161 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G029082P00LogY) * q11EdgeS005G029082P00LogP6) = N3.frac (60780460343949363121165500427470388093038725165174516950854846775675044220435957704155644542257785647082526848278173177201139587233706090765123605963) (4833971766305116281632085148488771877750019430870591485678186465928505309305141104970656363781413466174125334084296734993294718917359553047354912108152845216309) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1920472127269 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1920472127269 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3688213191617118133398361 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-278551128283 : Int) * (-278551128283 : Int) * (3688213191617118133398361 : Int) = (77590731067732322528089 : Int) * 1920472127269 * 1920472127269 := by decide +kernel
  have hBridge37 : (q11EdgeS005G029082P00LogY * q11EdgeS005G029082P00LogY) = N3.frac (77590731067732322528089) (3688213191617118133398361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G029082P00LogY ^ 2) = (q11EdgeS005G029082P00LogY * q11EdgeS005G029082P00LogY) := pow_two q11EdgeS005G029082P00LogY
  have hBridge39 : (q11EdgeS005G029082P00LogY ^ 2) = N3.frac (77590731067732322528089) (3688213191617118133398361) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3688213191617118133398361 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3688213191617118133398361 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3688213191617118133398361 - (77590731067732322528089 : Int) * 1) * (3688213191617118133398361 : Int) = (3610622460549385810870272 : Int) * 1 * 3688213191617118133398361 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G029082P00LogY ^ 2)) = N3.frac (3610622460549385810870272) (3688213191617118133398361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4833971766305116281632085148488771877750019430870591485678186465928505309305141104970656363781413466174125334084296734993294718917359553047354912108152845216309 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3688213191617118133398361 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (4732277155982457824440992454765047030549150180734215163053021779304047074898135700356839539941049014449074644977799993308977526330584302626045092408151997677568 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3610622460549385810870272 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (60780460343949363121165500427470388093038725165174516950854846775675044220435957704155644542257785647082526848278173177201139587233706090765123605963 : Int) * 3688213191617118133398361 * (4732277155982457824440992454765047030549150180734215163053021779304047074898135700356839539941049014449074644977799993308977526330584302626045092408151997677568 : Int) = (60780460343949363121165500427470388093038725165174516950854846775675044220435957704155644542257785647082526848278173177201139587233706090765123605963 : Int) * 4833971766305116281632085148488771877750019430870591485678186465928505309305141104970656363781413466174125334084296734993294718917359553047354912108152845216309 * (3610622460549385810870272 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G029082P00LogY) * q11EdgeS005G029082P00LogP6) / ((1 : Rat) - (q11EdgeS005G029082P00LogY ^ 2))) = N3.frac (60780460343949363121165500427470388093038725165174516950854846775675044220435957704155644542257785647082526848278173177201139587233706090765123605963) (4732277155982457824440992454765047030549150180734215163053021779304047074898135700356839539941049014449074644977799993308977526330584302626045092408151997677568) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (4732277155982457824440992454765047030549150180734215163053021779304047074898135700356839539941049014449074644977799993308977526330584302626045092408151997677568 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2366138577991228912220496227382523515274575090367107581526510889652023537449067850178419769970524507224537322488899996654488763165292151313022546204075998838784 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (60780460343949363121165500427470388093038725165174516950854846775675044220435957704155644542257785647082526848278173177201139587233706090765123605963 : Int) * (2366138577991228912220496227382523515274575090367107581526510889652023537449067850178419769970524507224537322488899996654488763165292151313022546204075998838784 : Int) = (60780460343949363121165500427470388093038725165174516950854846775675044220435957704155644542257785647082526848278173177201139587233706090765123605963 : Int) * 1 * 4732277155982457824440992454765047030549150180734215163053021779304047074898135700356839539941049014449074644977799993308977526330584302626045092408151997677568 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G029082P00LogY) * q11EdgeS005G029082P00LogP6) / ((1 : Rat) - (q11EdgeS005G029082P00LogY ^ 2)))) = N3.frac (60780460343949363121165500427470388093038725165174516950854846775675044220435957704155644542257785647082526848278173177201139587233706090765123605963) (2366138577991228912220496227382523515274575090367107581526510889652023537449067850178419769970524507224537322488899996654488763165292151313022546204075998838784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge61 : (q11EdgeS005G029082P00LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G029082P00LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge62 : (q11EdgeS005G029082P00LogK : Rat) = N3.frac (-1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (q11EdgeS005G029082P00LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((410480249747 : Int) * 1099511627776 - (820960499493 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G029082P00LogUp - q11EdgeS005G029082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (820960499493 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (820960499493 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (820960499493 : Int) = (1 : Int) * 1099511627776 * (820960499493 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G029082P00LogUp - q11EdgeS005G029082P00LogDown) / q11EdgeS005G029082P00LogDown) = N3.frac (1) (820960499493) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4541416480022734524924860858331815968536759421447903834254941667116853883024252962752136062384647676733949218860552379045032536669641650085 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2366138577991228912220496227382523515274575090367107581526510889652023537449067850178419769970524507224537322488899996654488763165292151313022546204075998838784 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (303654450842207710401630349180757184460237136597112139629235564172009687305963707439563870479550645093815623052742166237326057939545826085171226762856419850977280 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-1326758429355194786638187595463787448917631936235711739118253717810326022722239937480033778638520662289017598471352052766263758660031795848 : Int) * 2366138577991228912220496227382523515274575090367107581526510889652023537449067850178419769970524507224537322488899996654488763165292151313022546204075998838784 - (60780460343949363121165500427470388093038725165174516950854846775675044220435957704155644542257785647082526848278173177201139587233706090765123605963 : Int) * 4541416480022734524924860858331815968536759421447903834254941667116853883024252962752136062384647676733949218860552379045032536669641650085) * (303654450842207710401630349180757184460237136597112139629235564172009687305963707439563870479550645093815623052742166237326057939545826085171226762856419850977280 : Int) = (-88711551577301860371010912772248591557657191422992872223256612909400094016471781557140577613223267634962161754942561862880948707054652835787798256542474342695449 : Int) * 4541416480022734524924860858331815968536759421447903834254941667116853883024252962752136062384647676733949218860552379045032536669641650085 * 2366138577991228912220496227382523515274575090367107581526510889652023537449067850178419769970524507224537322488899996654488763165292151313022546204075998838784 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G029082P00LogY * q11EdgeS005G029082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G029082P00LogY) * q11EdgeS005G029082P00LogP6) / ((1 : Rat) - (q11EdgeS005G029082P00LogY ^ 2))))) = N3.frac (-88711551577301860371010912772248591557657191422992872223256612909400094016471781557140577613223267634962161754942561862880948707054652835787798256542474342695449) (303654450842207710401630349180757184460237136597112139629235564172009687305963707439563870479550645093815623052742166237326057939545826085171226762856419850977280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G029082P00LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (303654450842207710401630349180757184460237136597112139629235564172009687305963707439563870479550645093815623052742166237326057939545826085171226762856419850977280 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (28958745083065768280184779089046209760688508662902082407878452698899239283176775688129794166522087582952081971430031417591672700838644608037111927304880128000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-88711551577301860371010912772248591557657191422992872223256612909400094016471781557140577613223267634962161754942561862880948707054652835787798256542474342695449 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 303654450842207710401630349180757184460237136597112139629235564172009687305963707439563870479550645093815623052742166237326057939545826085171226762856419850977280) * (28958745083065768280184779089046209760688508662902082407878452698899239283176775688129794166522087582952081971430031417591672700838644608037111927304880128000000000000000000000 : Int) = (-28532865337663330578150799160420607295483479428355210563712289657676121853293235958542878138059050077397056419615924677456367732572802066937242224694113607266869678405150461129 : Int) * 303654450842207710401630349180757184460237136597112139629235564172009687305963707439563870479550645093815623052742166237326057939545826085171226762856419850977280 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G029082P00LogY * q11EdgeS005G029082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G029082P00LogY) * q11EdgeS005G029082P00LogP6) / ((1 : Rat) - (q11EdgeS005G029082P00LogY ^ 2))))) + ((q11EdgeS005G029082P00LogK : Rat) * L2.hi)) = N3.frac (-28532865337663330578150799160420607295483479428355210563712289657676121853293235958542878138059050077397056419615924677456367732572802066937242224694113607266869678405150461129) (28958745083065768280184779089046209760688508662902082407878452698899239283176775688129794166522087582952081971430031417591672700838644608037111927304880128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4541416480022734524924860858331815968536759421447903834254941667116853883024252962752136062384647676733949218860552379045032536669641650085 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2366138577991228912220496227382523515274575090367107581526510889652023537449067850178419769970524507224537322488899996654488763165292151313022546204075998838784 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (910963352526623131204891047542271553380711409791336418887706692516029061917891122318691611438651935281446869158226498711978173818637478255513680288569259552931840 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-1326758429355194786638187595463787448917631936235711739118253717810326022722239937480033778638520662289017598471352052766263758660031795848 : Int) * 2366138577991228912220496227382523515274575090367107581526510889652023537449067850178419769970524507224537322488899996654488763165292151313022546204075998838784 + (60780460343949363121165500427470388093038725165174516950854846775675044220435957704155644542257785647082526848278173177201139587233706090765123605963 : Int) * 4541416480022734524924860858331815968536759421447903834254941667116853883024252962752136062384647676733949218860552379045032536669641650085) * (910963352526623131204891047542271553380711409791336418887706692516029061917891122318691611438651935281446869158226498711978173818637478255513680288569259552931840 : Int) = (-266134654685104626648191728713448339343819375437338798292585460676042050032145560621686045407469956607347990316574139915468652774719081025193441079738277851494837 : Int) * 4541416480022734524924860858331815968536759421447903834254941667116853883024252962752136062384647676733949218860552379045032536669641650085 * 2366138577991228912220496227382523515274575090367107581526510889652023537449067850178419769970524507224537322488899996654488763165292151313022546204075998838784 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G029082P00LogY * q11EdgeS005G029082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G029082P00LogY) * q11EdgeS005G029082P00LogP6) / ((1 : Rat) - (q11EdgeS005G029082P00LogY ^ 2))))) = N3.frac (-266134654685104626648191728713448339343819375437338798292585460676042050032145560621686045407469956607347990316574139915468652774719081025193441079738277851494837) (910963352526623131204891047542271553380711409791336418887706692516029061917891122318691611438651935281446869158226498711978173818637478255513680288569259552931840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (910963352526623131204891047542271553380711409791336418887706692516029061917891122318691611438651935281446869158226498711978173818637478255513680288569259552931840 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (820960499493 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (910963352526623131204891047542271553380711409791336418887706692516029061917891122318691611438651935281446869158226498711978173818637478255513680288569259552931840 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-266134654685104626648191728713448339343819375437338798292585460676042050032145560621686045407469956607347990316574139915468652774719081025193441079738277851494837 : Int) * 820960499493 + (1 : Int) * 910963352526623131204891047542271553380711409791336418887706692516029061917891122318691611438651935281446869158226498711978173818637478255513680288569259552931840) * (910963352526623131204891047542271553380711409791336418887706692516029061917891122318691611438651935281446869158226498711978173818637478255513680288569259552931840 : Int) = (-266134654683994995486778717819451262053500547991228593325392507620134325005349209700413169258856180647620529194067917437933032857777233674793325501816596749547957 : Int) * 910963352526623131204891047542271553380711409791336418887706692516029061917891122318691611438651935281446869158226498711978173818637478255513680288569259552931840 * 820960499493 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G029082P00LogY * q11EdgeS005G029082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G029082P00LogY) * q11EdgeS005G029082P00LogP6) / ((1 : Rat) - (q11EdgeS005G029082P00LogY ^ 2))))) + ((q11EdgeS005G029082P00LogUp - q11EdgeS005G029082P00LogDown) / q11EdgeS005G029082P00LogDown)) = N3.frac (-266134654683994995486778717819451262053500547991228593325392507620134325005349209700413169258856180647620529194067917437933032857777233674793325501816596749547957) (910963352526623131204891047542271553380711409791336418887706692516029061917891122318691611438651935281446869158226498711978173818637478255513680288569259552931840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G029082P00LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (910963352526623131204891047542271553380711409791336418887706692516029061917891122318691611438651935281446869158226498711978173818637478255513680288569259552931840 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (86876235249197304840554337267138629282065525988706247223635358096697717849530327064389382499566262748856245914290094252775018102515933824111335781914640384000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-266134654683994995486778717819451262053500547991228593325392507620134325005349209700413169258856180647620529194067917437933032857777233674793325501816596749547957 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 910963352526623131204891047542271553380711409791336418887706692516029061917891122318691611438651935281446869158226498711978173818637478255513680288569259552931840) * (86876235249197304840554337267138629282065525988706247223635358096697717849530327064389382499566262748856245914290094252775018102515933824111335781914640384000000000000000000000 : Int) = (-85598596008420882234791430240945322581614554445907354666127900379635297869702377699892722792822902816688177803559991355100954762836723677915718426551454767113690425568790649253 : Int) * 910963352526623131204891047542271553380711409791336418887706692516029061917891122318691611438651935281446869158226498711978173818637478255513680288569259552931840 * 1000000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G029082P00LogY * q11EdgeS005G029082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G029082P00LogY) * q11EdgeS005G029082P00LogP6) / ((1 : Rat) - (q11EdgeS005G029082P00LogY ^ 2))))) + ((q11EdgeS005G029082P00LogUp - q11EdgeS005G029082P00LogDown) / q11EdgeS005G029082P00LogDown)) + ((q11EdgeS005G029082P00LogK : Rat) * L2.lo)) = N3.frac (-85598596008420882234791430240945322581614554445907354666127900379635297869702377699892722792822902816688177803559991355100954762836723677915718426551454767113690425568790649253) (86876235249197304840554337267138629282065525988706247223635358096697717849530327064389382499566262748856245914290094252775018102515933824111335781914640384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (28958745083065768280184779089046209760688508662902082407878452698899239283176775688129794166522087582952081971430031417591672700838644608037111927304880128000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (-1083341737446 : Int) * 28958745083065768280184779089046209760688508662902082407878452698899239283176775688129794166522087582952081971430031417591672700838644608037111927304880128000000000000000000000 ≤ (-28532865337663330578150799160420607295483479428355210563712289657676121853293235958542878138059050077397056419615924677456367732572802066937242224694113607266869678405150461129 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-28532865337663330578150799160420607295483479428355210563712289657676121853293235958542878138059050077397056419615924677456367732572802066937242224694113607266869678405150461129 : Int) * 1099511627776 < ((-1083341737446 : Int)+1) * 28958745083065768280184779089046209760688508662902082407878452698899239283176775688129794166522087582952081971430031417591672700838644608037111927304880128000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G029082P00LogY * q11EdgeS005G029082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G029082P00LogY) * q11EdgeS005G029082P00LogP6) / ((1 : Rat) - (q11EdgeS005G029082P00LogY ^ 2))))) + ((q11EdgeS005G029082P00LogK : Rat) * L2.hi))) = N3.frac (-1083341737446) 1099511627776 := root129_rdn_cert (-1083341737446 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (86876235249197304840554337267138629282065525988706247223635358096697717849530327064389382499566262748856245914290094252775018102515933824111335781914640384000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((-1083341737387 : Int)-1) * 86876235249197304840554337267138629282065525988706247223635358096697717849530327064389382499566262748856245914290094252775018102515933824111335781914640384000000000000000000000 < (-85598596008420882234791430240945322581614554445907354666127900379635297869702377699892722792822902816688177803559991355100954762836723677915718426551454767113690425568790649253 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-85598596008420882234791430240945322581614554445907354666127900379635297869702377699892722792822902816688177803559991355100954762836723677915718426551454767113690425568790649253 : Int) * 1099511627776 ≤ (-1083341737387 : Int) * 86876235249197304840554337267138629282065525988706247223635358096697717849530327064389382499566262748856245914290094252775018102515933824111335781914640384000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G029082P00LogY * q11EdgeS005G029082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G029082P00LogY) * q11EdgeS005G029082P00LogP6) / ((1 : Rat) - (q11EdgeS005G029082P00LogY ^ 2))))) + ((q11EdgeS005G029082P00LogUp - q11EdgeS005G029082P00LogDown) / q11EdgeS005G029082P00LogDown)) + ((q11EdgeS005G029082P00LogK : Rat) * L2.lo))) = N3.frac (-1083341737387) 1099511627776 := root129_rup_cert (-1083341737387 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G029082P00LogPositive.lo = N3.frac (-541670868723) (549755813888) := by simp only [q11EdgeS005G029082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G029082P00LogPositive.hi = N3.frac (-1083341737387) (1099511627776) := by simp only [q11EdgeS005G029082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-1083341737446 : Int) * 549755813888 = (-541670868723 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G029082P00LogY * q11EdgeS005G029082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G029082P00LogY) * q11EdgeS005G029082P00LogP6) / ((1 : Rat) - (q11EdgeS005G029082P00LogY ^ 2))))) + ((q11EdgeS005G029082P00LogK : Rat) * L2.hi))) = q11EdgeS005G029082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-1083341737387 : Int) * 1099511627776 = (-1083341737387 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G029082P00LogY * q11EdgeS005G029082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G029082P00LogY) * q11EdgeS005G029082P00LogP6) / ((1 : Rat) - (q11EdgeS005G029082P00LogY ^ 2))))) + ((q11EdgeS005G029082P00LogUp - q11EdgeS005G029082P00LogDown) / q11EdgeS005G029082P00LogDown)) + ((q11EdgeS005G029082P00LogK : Rat) * L2.lo))) = q11EdgeS005G029082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G029082P00LogValue : QI := ⟨((-541670868723 : Rat) / 549755813888), ((-1083341737387 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G029082P00LogValue_exact : logI q11EdgeS005G029082P00LogArgument = q11EdgeS005G029082P00LogValue := by
  refine q11LogI082_exact q11EdgeS005G029082P00LogArgument q11EdgeS005G029082P00LogK q11EdgeS005G029082P00LogPositive q11EdgeS005G029082P00LogValue q11EdgeS005G029082P00LogK_exact q11EdgeS005G029082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P00LogArgument = N3.frac (1382506473776094270130087303484963121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (3703179249987585076227111978025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 3703179249987585076227111978025000000 < (1382506473776094270130087303484963121 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G029082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G029082P00LogPositive.lo = N3.frac (-541670868723) (549755813888) := by simp only [q11EdgeS005G029082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G029082P00LogPositive.hi = N3.frac (-1083341737387) (1099511627776) := by simp only [q11EdgeS005G029082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G029082P00LogValue.lo = N3.frac (-541670868723) (549755813888) := by simp only [q11EdgeS005G029082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G029082P00LogValue.hi = N3.frac (-1083341737387) (1099511627776) := by simp only [q11EdgeS005G029082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-541670868723 : Int) * 549755813888 = (-541670868723 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G029082P00LogPositive.lo = q11EdgeS005G029082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-1083341737387 : Int) * 1099511627776 = (-1083341737387 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G029082P00LogPositive.hi = q11EdgeS005G029082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G029082P00AtanMagnitude : Rat := ((50061747454228721 : Rat) / 120672294250000000)
def q11EdgeS005G029082P00AtanReduced : Rat := ((50061747454228721 : Rat) / 120672294250000000)
def q11EdgeS005G029082P00AtanRatio : Rat := ((-20548799341542558 : Rat) / 291406335954228721)
def q11EdgeS005G029082P00AtanDown : Rat := ((-1211455075 : Rat) / 17179869184)
def q11EdgeS005G029082P00AtanUp : Rat := ((-77533124799 : Rat) / 1099511627776)
def q11EdgeS005G029082P00AtanIndex : Nat := 2
theorem q11EdgeS005G029082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G029082P00AtanArgument = q11EdgeS005G029082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G029082P00AtanArgument = N3.frac (-50061747454228721) (120672294250000000) := by simp only [q11EdgeS005G029082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (120672294250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-50061747454228721 : Int) * 1 < (0 : Int) * 120672294250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G029082P00AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G029082P00AtanArgument) = N3.frac (50061747454228721) (120672294250000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-50061747454228721) (120672294250000000))
  have hBridge8 : q11EdgeS005G029082P00AtanMagnitude = N3.frac (50061747454228721) (120672294250000000) := by simp only [q11EdgeS005G029082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (120672294250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (120672294250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (50061747454228721 : Int) * 120672294250000000 = (50061747454228721 : Int) * 120672294250000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G029082P00AtanArgument) = q11EdgeS005G029082P00AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G029082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G029082P00AtanMagnitude = q11EdgeS005G029082P00AtanReduced := by
  have hBridge1 : q11EdgeS005G029082P00AtanMagnitude = N3.frac (50061747454228721) (120672294250000000) := by simp only [q11EdgeS005G029082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (120672294250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (50061747454228721 : Int) * 1 ≤ (1 : Int) * 120672294250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G029082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G029082P00AtanReduced = N3.frac (50061747454228721) (120672294250000000) := by simp only [q11EdgeS005G029082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (120672294250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (120672294250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (50061747454228721 : Int) * 120672294250000000 = (50061747454228721 : Int) * 120672294250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G029082P00AtanMagnitude = q11EdgeS005G029082P00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G029082P00AtanIndex_exact : atIdx q11EdgeS005G029082P00AtanReduced = q11EdgeS005G029082P00AtanIndex := by
  have hBridge1 : q11EdgeS005G029082P00AtanReduced = N3.frac (50061747454228721) (120672294250000000) := by simp only [q11EdgeS005G029082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (120672294250000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 120672294250000000 ≤ (50061747454228721 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G029082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (120672294250000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 120672294250000000 ≤ (50061747454228721 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G029082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (120672294250000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (50061747454228721 : Int) * 8 < (5 : Int) * 120672294250000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G029082P00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G029082P00AtanIndex]
theorem q11EdgeS005G029082P00AtanRatio_exact : (q11EdgeS005G029082P00AtanReduced - (q11EdgeS005G029082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G029082P00AtanReduced * ((q11EdgeS005G029082P00AtanIndex : Rat) / 4)) = q11EdgeS005G029082P00AtanRatio := by
  have hBridge1 : q11EdgeS005G029082P00AtanReduced = N3.frac (50061747454228721) (120672294250000000) := by simp only [q11EdgeS005G029082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G029082P00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G029082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G029082P00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G029082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (120672294250000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (120672294250000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((50061747454228721 : Int) * 2 - (1 : Int) * 120672294250000000) * (120672294250000000 : Int) = (-10274399670771279 : Int) * 120672294250000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G029082P00AtanReduced - ((q11EdgeS005G029082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-10274399670771279) (120672294250000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (120672294250000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (241344588500000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (50061747454228721 : Int) * (1 : Int) * (241344588500000000 : Int) = (50061747454228721 : Int) * 120672294250000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G029082P00AtanReduced * ((q11EdgeS005G029082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (50061747454228721) (241344588500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (241344588500000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (241344588500000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 241344588500000000 + (50061747454228721 : Int) * 1) * (241344588500000000 : Int) = (291406335954228721 : Int) * 1 * 241344588500000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G029082P00AtanReduced * ((q11EdgeS005G029082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (291406335954228721) (241344588500000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (120672294250000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (241344588500000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (291406335954228721 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (291406335954228721 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-10274399670771279 : Int) * 241344588500000000 * (291406335954228721 : Int) = (-20548799341542558 : Int) * 120672294250000000 * (291406335954228721 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G029082P00AtanReduced - ((q11EdgeS005G029082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G029082P00AtanReduced * ((q11EdgeS005G029082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-20548799341542558) (291406335954228721) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G029082P00AtanRatio = N3.frac (-20548799341542558) (291406335954228721) := by simp only [q11EdgeS005G029082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (291406335954228721 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (291406335954228721 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-20548799341542558 : Int) * 291406335954228721 = (-20548799341542558 : Int) * 291406335954228721 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G029082P00AtanReduced - ((q11EdgeS005G029082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G029082P00AtanReduced * ((q11EdgeS005G029082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G029082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G029082P00AtanDown_exact : rdn q11EdgeS005G029082P00AtanRatio = q11EdgeS005G029082P00AtanDown := by
  have hBridge1 : q11EdgeS005G029082P00AtanRatio = N3.frac (-20548799341542558) (291406335954228721) := by simp only [q11EdgeS005G029082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (291406335954228721 : Nat) := by decide +kernel
  have hInt3 : (-77533124800 : Int) * 291406335954228721 ≤ (-20548799341542558 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-20548799341542558 : Int) * 1099511627776 < ((-77533124800 : Int)+1) * 291406335954228721 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G029082P00AtanRatio) = N3.frac (-77533124800) 1099511627776 := root129_rdn_cert (-77533124800 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G029082P00AtanDown = N3.frac (-1211455075) (17179869184) := by simp only [q11EdgeS005G029082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-77533124800 : Int) * 17179869184 = (-1211455075 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G029082P00AtanRatio) = q11EdgeS005G029082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G029082P00AtanUp_exact : rup q11EdgeS005G029082P00AtanRatio = q11EdgeS005G029082P00AtanUp := by
  have hBridge1 : q11EdgeS005G029082P00AtanRatio = N3.frac (-20548799341542558) (291406335954228721) := by simp only [q11EdgeS005G029082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (291406335954228721 : Nat) := by decide +kernel
  have hInt3 : ((-77533124799 : Int)-1) * 291406335954228721 < (-20548799341542558 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-20548799341542558 : Int) * 1099511627776 ≤ (-77533124799 : Int) * 291406335954228721 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G029082P00AtanRatio) = N3.frac (-77533124799) 1099511627776 := root129_rup_cert (-77533124799 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G029082P00AtanUp = N3.frac (-77533124799) (1099511627776) := by simp only [q11EdgeS005G029082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-77533124799 : Int) * 1099511627776 = (-77533124799 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G029082P00AtanRatio) = q11EdgeS005G029082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G029082P00AtanH0 : Rat := ((1549578076788744366057947935533399224571618432341644328528339839551846817219173774472065969449212831508393 : Rat) / (693 * 2 ^ 340))
def q11EdgeS005G029082P00AtanH1 : Rat := ((1747743694104644907451937635598668141344246205187165531931879472969851747737591541151 : Rat) / (693 * 2 ^ 272))
def q11EdgeS005G029082P00AtanH2 : Rat := ((17754688018492788221316554715799925641875657692421600284381185213 : Rat) / (3465 * 2 ^ 204))
def q11EdgeS005G029082P00AtanH3 : Rat := ((8590898224282710263483791106877337439120239 : Rat) / (693 * 2 ^ 136))
def q11EdgeS005G029082P00AtanH4 : Rat := ((3233418346384191783791 : Rat) / (99 * 2 ^ 68))
def q11EdgeS005G029082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G029082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G029082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G029082P00AtanP1 : Rat := ((1467623398743255625 : Rat) / (1 * 2 ^ 68))
def q11EdgeS005G029082P00AtanP2 : Rat := ((2153918440538705096442656424094140625 : Rat) / (1 * 2 ^ 136))
def q11EdgeS005G029082P00AtanP3 : Rat := ((3161141102319187320882709726422743613102699299072265625 : Rat) / (1 * 2 ^ 204))
def q11EdgeS005G029082P00AtanP4 : Rat := ((4639364648492687282189835329814951335350496186648061680840112457275390625 : Rat) / (1 * 2 ^ 272))
def q11EdgeS005G029082P00AtanP5 : Rat := ((6808840113430147158657168601657027016700425523534988151415379078880006920342350006103515625 : Rat) / (1 * 2 ^ 340))
def q11EdgeS005G029082P00AtanP6 : Rat := ((9992813068771766722661073820472502430582650905835908492930926981051818002581238882846340909063816070556640625 : Rat) / (1 * 2 ^ 408))
theorem q11EdgeS005G029082P00AtanH6_exact : hsum (-q11EdgeS005G029082P00AtanDown ^ 2) 6 0 = q11EdgeS005G029082P00AtanH6 := by
  have hBridge1 : q11EdgeS005G029082P00AtanDown = N3.frac (-1211455075) (17179869184) := by simp only [q11EdgeS005G029082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1211455075 : Int) * (-1211455075 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1467623398743255625 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G029082P00AtanDown * q11EdgeS005G029082P00AtanDown) = N3.frac (1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P00AtanDown ^ 2) = (q11EdgeS005G029082P00AtanDown * q11EdgeS005G029082P00AtanDown) := pow_two q11EdgeS005G029082P00AtanDown
  have hBridge8 : (q11EdgeS005G029082P00AtanDown ^ 2) = N3.frac (1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P00AtanDown ^ 2)) = N3.frac (-1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G029082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G029082P00AtanH5_exact : hsum (-q11EdgeS005G029082P00AtanDown ^ 2) 5 1 = q11EdgeS005G029082P00AtanH5 := by
  have hBridge1 : q11EdgeS005G029082P00AtanDown = N3.frac (-1211455075) (17179869184) := by simp only [q11EdgeS005G029082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1211455075 : Int) * (-1211455075 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1467623398743255625 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G029082P00AtanDown * q11EdgeS005G029082P00AtanDown) = N3.frac (1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P00AtanDown ^ 2) = (q11EdgeS005G029082P00AtanDown * q11EdgeS005G029082P00AtanDown) := pow_two q11EdgeS005G029082P00AtanDown
  have hBridge8 : (q11EdgeS005G029082P00AtanDown ^ 2) = N3.frac (1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P00AtanDown ^ 2)) = N3.frac (-1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1467623398743255625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P00AtanDown ^ 2)) * q11EdgeS005G029082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G029082P00AtanDown ^ 2)) * q11EdgeS005G029082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G029082P00AtanDown ^ 2)) * q11EdgeS005G029082P00AtanH6)) = q11EdgeS005G029082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P00AtanDown ^ 2) 5 0 q11EdgeS005G029082P00AtanH6 q11EdgeS005G029082P00AtanH5 q11EdgeS005G029082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3b72d53c97494c05 : q11EdgeS005G029082P00AtanH4 = N3.frac (3233418346384191783791) (((99 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS005G029082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P00AtanH4_exact : hsum (-q11EdgeS005G029082P00AtanDown ^ 2) 4 2 = q11EdgeS005G029082P00AtanH4 := by
  have hBridge1 : q11EdgeS005G029082P00AtanDown = N3.frac (-1211455075) (17179869184) := by simp only [q11EdgeS005G029082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1211455075 : Int) * (-1211455075 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1467623398743255625 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G029082P00AtanDown * q11EdgeS005G029082P00AtanDown) = N3.frac (1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P00AtanDown ^ 2) = (q11EdgeS005G029082P00AtanDown * q11EdgeS005G029082P00AtanDown) := pow_two q11EdgeS005G029082P00AtanDown
  have hBridge8 : (q11EdgeS005G029082P00AtanDown ^ 2) = N3.frac (1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P00AtanDown ^ 2)) = N3.frac (-1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P00AtanH4 = N3.frac (3233418346384191783791) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_3b72d53c97494c05
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1467623398743255625 : Int) * (1 : Int) * (((11 * 2 ^ 68 : Nat) : Int) : Int) = (-1467623398743255625 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P00AtanDown ^ 2)) * q11EdgeS005G029082P00AtanH5) = N3.frac (-1467623398743255625) (((11 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 68 : Nat) : Int) + (-1467623398743255625 : Int) * 9) * (((99 * 2 ^ 68 : Nat) : Int) : Int) = (3233418346384191783791 : Int) * 9 * ((11 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G029082P00AtanDown ^ 2)) * q11EdgeS005G029082P00AtanH5)) = N3.frac (3233418346384191783791) (((99 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3233418346384191783791 : Int) * ((99 * 2 ^ 68 : Nat) : Int) = (3233418346384191783791 : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G029082P00AtanDown ^ 2)) * q11EdgeS005G029082P00AtanH5)) = q11EdgeS005G029082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P00AtanDown ^ 2) 4 1 q11EdgeS005G029082P00AtanH5 q11EdgeS005G029082P00AtanH4 q11EdgeS005G029082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_81587761e0589d0b : q11EdgeS005G029082P00AtanH3 = N3.frac (8590898224282710263483791106877337439120239) (((693 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS005G029082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P00AtanH3_exact : hsum (-q11EdgeS005G029082P00AtanDown ^ 2) 3 3 = q11EdgeS005G029082P00AtanH3 := by
  have hBridge1 : q11EdgeS005G029082P00AtanDown = N3.frac (-1211455075) (17179869184) := by simp only [q11EdgeS005G029082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1211455075 : Int) * (-1211455075 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1467623398743255625 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G029082P00AtanDown * q11EdgeS005G029082P00AtanDown) = N3.frac (1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P00AtanDown ^ 2) = (q11EdgeS005G029082P00AtanDown * q11EdgeS005G029082P00AtanDown) := pow_two q11EdgeS005G029082P00AtanDown
  have hBridge8 : (q11EdgeS005G029082P00AtanDown ^ 2) = N3.frac (1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P00AtanDown ^ 2)) = N3.frac (-1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P00AtanH3 = N3.frac (8590898224282710263483791106877337439120239) (((693 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_81587761e0589d0b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P00AtanH4 = N3.frac (3233418346384191783791) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_3b72d53c97494c05
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1467623398743255625 : Int) * (3233418346384191783791 : Int) * (((99 * 2 ^ 136 : Nat) : Int) : Int) = (-4745440423079164933139277696199444574375 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P00AtanDown ^ 2)) * q11EdgeS005G029082P00AtanH4) = N3.frac (-4745440423079164933139277696199444574375) (((99 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 136 : Nat) : Int) + (-4745440423079164933139277696199444574375 : Int) * 7) * (((693 * 2 ^ 136 : Nat) : Int) : Int) = (8590898224282710263483791106877337439120239 : Int) * 7 * ((99 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G029082P00AtanDown ^ 2)) * q11EdgeS005G029082P00AtanH4)) = N3.frac (8590898224282710263483791106877337439120239) (((693 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8590898224282710263483791106877337439120239 : Int) * ((693 * 2 ^ 136 : Nat) : Int) = (8590898224282710263483791106877337439120239 : Int) * ((693 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G029082P00AtanDown ^ 2)) * q11EdgeS005G029082P00AtanH4)) = q11EdgeS005G029082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P00AtanDown ^ 2) 3 2 q11EdgeS005G029082P00AtanH4 q11EdgeS005G029082P00AtanH3 q11EdgeS005G029082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_11f4d7ae60d370e9 : q11EdgeS005G029082P00AtanH2 = N3.frac (17754688018492788221316554715799925641875657692421600284381185213) (((3465 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS005G029082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P00AtanH2_exact : hsum (-q11EdgeS005G029082P00AtanDown ^ 2) 2 4 = q11EdgeS005G029082P00AtanH2 := by
  have hBridge1 : q11EdgeS005G029082P00AtanDown = N3.frac (-1211455075) (17179869184) := by simp only [q11EdgeS005G029082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1211455075 : Int) * (-1211455075 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1467623398743255625 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G029082P00AtanDown * q11EdgeS005G029082P00AtanDown) = N3.frac (1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P00AtanDown ^ 2) = (q11EdgeS005G029082P00AtanDown * q11EdgeS005G029082P00AtanDown) := pow_two q11EdgeS005G029082P00AtanDown
  have hBridge8 : (q11EdgeS005G029082P00AtanDown ^ 2) = N3.frac (1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P00AtanDown ^ 2)) = N3.frac (-1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P00AtanH2 = N3.frac (17754688018492788221316554715799925641875657692421600284381185213) (((3465 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_11f4d7ae60d370e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P00AtanH3 = N3.frac (8590898224282710263483791106877337439120239) (((693 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_81587761e0589d0b
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1467623398743255625 : Int) * (8590898224282710263483791106877337439120239 : Int) * (((693 * 2 ^ 204 : Nat) : Int) : Int) = (-12608203250179190778544192815777058978105820528401334688094375 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((693 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P00AtanDown ^ 2)) * q11EdgeS005G029082P00AtanH3) = N3.frac (-12608203250179190778544192815777058978105820528401334688094375) (((693 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 204 : Nat) : Int) + (-12608203250179190778544192815777058978105820528401334688094375 : Int) * 5) * (((3465 * 2 ^ 204 : Nat) : Int) : Int) = (17754688018492788221316554715799925641875657692421600284381185213 : Int) * 5 * ((693 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G029082P00AtanDown ^ 2)) * q11EdgeS005G029082P00AtanH3)) = N3.frac (17754688018492788221316554715799925641875657692421600284381185213) (((3465 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (17754688018492788221316554715799925641875657692421600284381185213 : Int) * ((3465 * 2 ^ 204 : Nat) : Int) = (17754688018492788221316554715799925641875657692421600284381185213 : Int) * ((3465 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G029082P00AtanDown ^ 2)) * q11EdgeS005G029082P00AtanH3)) = q11EdgeS005G029082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P00AtanDown ^ 2) 2 3 q11EdgeS005G029082P00AtanH3 q11EdgeS005G029082P00AtanH2 q11EdgeS005G029082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_61eaffbd96e01fba : q11EdgeS005G029082P00AtanH1 = N3.frac (1747743694104644907451937635598668141344246205187165531931879472969851747737591541151) (((693 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS005G029082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P00AtanH1_exact : hsum (-q11EdgeS005G029082P00AtanDown ^ 2) 1 5 = q11EdgeS005G029082P00AtanH1 := by
  have hBridge1 : q11EdgeS005G029082P00AtanDown = N3.frac (-1211455075) (17179869184) := by simp only [q11EdgeS005G029082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1211455075 : Int) * (-1211455075 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1467623398743255625 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G029082P00AtanDown * q11EdgeS005G029082P00AtanDown) = N3.frac (1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P00AtanDown ^ 2) = (q11EdgeS005G029082P00AtanDown * q11EdgeS005G029082P00AtanDown) := pow_two q11EdgeS005G029082P00AtanDown
  have hBridge8 : (q11EdgeS005G029082P00AtanDown ^ 2) = N3.frac (1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P00AtanDown ^ 2)) = N3.frac (-1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P00AtanH1 = N3.frac (1747743694104644907451937635598668141344246205187165531931879472969851747737591541151) (((693 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_61eaffbd96e01fba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P00AtanH2 = N3.frac (17754688018492788221316554715799925641875657692421600284381185213) (((3465 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_11f4d7ae60d370e9
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1467623398743255625 : Int) * (17754688018492788221316554715799925641875657692421600284381185213 : Int) * (((693 * 2 ^ 272 : Nat) : Int) : Int) = (-5211439114665308885545569386616497071363090988788489197685631130487665865545814625 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((3465 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P00AtanDown ^ 2)) * q11EdgeS005G029082P00AtanH2) = N3.frac (-5211439114665308885545569386616497071363090988788489197685631130487665865545814625) (((693 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 272 : Nat) : Int) + (-5211439114665308885545569386616497071363090988788489197685631130487665865545814625 : Int) * 3) * (((693 * 2 ^ 272 : Nat) : Int) : Int) = (1747743694104644907451937635598668141344246205187165531931879472969851747737591541151 : Int) * 3 * ((693 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G029082P00AtanDown ^ 2)) * q11EdgeS005G029082P00AtanH2)) = N3.frac (1747743694104644907451937635598668141344246205187165531931879472969851747737591541151) (((693 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1747743694104644907451937635598668141344246205187165531931879472969851747737591541151 : Int) * ((693 * 2 ^ 272 : Nat) : Int) = (1747743694104644907451937635598668141344246205187165531931879472969851747737591541151 : Int) * ((693 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G029082P00AtanDown ^ 2)) * q11EdgeS005G029082P00AtanH2)) = q11EdgeS005G029082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P00AtanDown ^ 2) 1 4 q11EdgeS005G029082P00AtanH2 q11EdgeS005G029082P00AtanH1 q11EdgeS005G029082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2223803849896193 : q11EdgeS005G029082P00AtanH0 = N3.frac (1549578076788744366057947935533399224571618432341644328528339839551846817219173774472065969449212831508393) (((693 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS005G029082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P00AtanH0_exact : hsum (-q11EdgeS005G029082P00AtanDown ^ 2) 0 6 = q11EdgeS005G029082P00AtanH0 := by
  have hBridge1 : q11EdgeS005G029082P00AtanDown = N3.frac (-1211455075) (17179869184) := by simp only [q11EdgeS005G029082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1211455075 : Int) * (-1211455075 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1467623398743255625 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G029082P00AtanDown * q11EdgeS005G029082P00AtanDown) = N3.frac (1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082P00AtanDown ^ 2) = (q11EdgeS005G029082P00AtanDown * q11EdgeS005G029082P00AtanDown) := pow_two q11EdgeS005G029082P00AtanDown
  have hBridge8 : (q11EdgeS005G029082P00AtanDown ^ 2) = N3.frac (1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082P00AtanDown ^ 2)) = N3.frac (-1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082P00AtanH0 = N3.frac (1549578076788744366057947935533399224571618432341644328528339839551846817219173774472065969449212831508393) (((693 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_2223803849896193
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082P00AtanH1 = N3.frac (1747743694104644907451937635598668141344246205187165531931879472969851747737591541151) (((693 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_61eaffbd96e01fba
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1467623398743255625 : Int) * (1747743694104644907451937635598668141344246205187165531931879472969851747737591541151 : Int) * (((693 * 2 ^ 340 : Nat) : Int) : Int) = (-2565029540473951858359564900532660166681897241967799157352607416060949508677760676882133388010899724375 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((693 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082P00AtanDown ^ 2)) * q11EdgeS005G029082P00AtanH1) = N3.frac (-2565029540473951858359564900532660166681897241967799157352607416060949508677760676882133388010899724375) (((693 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 340 : Nat) : Int) + (-2565029540473951858359564900532660166681897241967799157352607416060949508677760676882133388010899724375 : Int) * 1) * (((693 * 2 ^ 340 : Nat) : Int) : Int) = (1549578076788744366057947935533399224571618432341644328528339839551846817219173774472065969449212831508393 : Int) * 1 * ((693 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G029082P00AtanDown ^ 2)) * q11EdgeS005G029082P00AtanH1)) = N3.frac (1549578076788744366057947935533399224571618432341644328528339839551846817219173774472065969449212831508393) (((693 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1549578076788744366057947935533399224571618432341644328528339839551846817219173774472065969449212831508393 : Int) * ((693 * 2 ^ 340 : Nat) : Int) = (1549578076788744366057947935533399224571618432341644328528339839551846817219173774472065969449212831508393 : Int) * ((693 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G029082P00AtanDown ^ 2)) * q11EdgeS005G029082P00AtanH1)) = q11EdgeS005G029082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082P00AtanDown ^ 2) 0 5 q11EdgeS005G029082P00AtanH1 q11EdgeS005G029082P00AtanH0 q11EdgeS005G029082P00AtanH1_exact hBridge33
theorem q11EdgeS005G029082P00AtanP0_exact : (q11EdgeS005G029082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G029082P00AtanP0 := by
  have hBridge1 : q11EdgeS005G029082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G029082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2387d417ebf08563 : q11EdgeS005G029082P00AtanP1 = N3.frac (1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS005G029082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P00AtanP1_exact : (q11EdgeS005G029082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G029082P00AtanP1 := by
  have hBridge1 : q11EdgeS005G029082P00AtanP1 = N3.frac (1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_2387d417ebf08563
  have hBridge2 : q11EdgeS005G029082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082P00AtanDown = N3.frac (-1211455075) (17179869184) := by simp only [q11EdgeS005G029082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1211455075 : Int) * (-1211455075 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1467623398743255625 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G029082P00AtanDown * q11EdgeS005G029082P00AtanDown) = N3.frac (1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P00AtanDown ^ 2) = (q11EdgeS005G029082P00AtanDown * q11EdgeS005G029082P00AtanDown) := pow_two q11EdgeS005G029082P00AtanDown
  have hBridge10 : (q11EdgeS005G029082P00AtanDown ^ 2) = N3.frac (1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1467623398743255625 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1467623398743255625 : Int) * 1 * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P00AtanP0 * (q11EdgeS005G029082P00AtanDown ^ 2)) = N3.frac (1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1467623398743255625 : Int) * ((1 * 2 ^ 68 : Nat) : Int) = (1467623398743255625 : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P00AtanP0 * (q11EdgeS005G029082P00AtanDown ^ 2)) = q11EdgeS005G029082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P00AtanDown ^ 2) 0 q11EdgeS005G029082P00AtanP0 q11EdgeS005G029082P00AtanP1 q11EdgeS005G029082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e24914072d35da2c : q11EdgeS005G029082P00AtanP2 = N3.frac (2153918440538705096442656424094140625) (((1 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS005G029082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P00AtanP2_exact : (q11EdgeS005G029082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G029082P00AtanP2 := by
  have hBridge1 : q11EdgeS005G029082P00AtanP2 = N3.frac (2153918440538705096442656424094140625) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_e24914072d35da2c
  have hBridge2 : q11EdgeS005G029082P00AtanP1 = N3.frac (1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_2387d417ebf08563
  have hBridge3 : q11EdgeS005G029082P00AtanDown = N3.frac (-1211455075) (17179869184) := by simp only [q11EdgeS005G029082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1211455075 : Int) * (-1211455075 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1467623398743255625 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G029082P00AtanDown * q11EdgeS005G029082P00AtanDown) = N3.frac (1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P00AtanDown ^ 2) = (q11EdgeS005G029082P00AtanDown * q11EdgeS005G029082P00AtanDown) := pow_two q11EdgeS005G029082P00AtanDown
  have hBridge10 : (q11EdgeS005G029082P00AtanDown ^ 2) = N3.frac (1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1467623398743255625 : Int) * (1467623398743255625 : Int) * (((1 * 2 ^ 136 : Nat) : Int) : Int) = (2153918440538705096442656424094140625 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P00AtanP1 * (q11EdgeS005G029082P00AtanDown ^ 2)) = N3.frac (2153918440538705096442656424094140625) (((1 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2153918440538705096442656424094140625 : Int) * ((1 * 2 ^ 136 : Nat) : Int) = (2153918440538705096442656424094140625 : Int) * ((1 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P00AtanP1 * (q11EdgeS005G029082P00AtanDown ^ 2)) = q11EdgeS005G029082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P00AtanDown ^ 2) 1 q11EdgeS005G029082P00AtanP1 q11EdgeS005G029082P00AtanP2 q11EdgeS005G029082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a7671d73dfb656e7 : q11EdgeS005G029082P00AtanP3 = N3.frac (3161141102319187320882709726422743613102699299072265625) (((1 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS005G029082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P00AtanP3_exact : (q11EdgeS005G029082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G029082P00AtanP3 := by
  have hBridge1 : q11EdgeS005G029082P00AtanP3 = N3.frac (3161141102319187320882709726422743613102699299072265625) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_a7671d73dfb656e7
  have hBridge2 : q11EdgeS005G029082P00AtanP2 = N3.frac (2153918440538705096442656424094140625) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_e24914072d35da2c
  have hBridge3 : q11EdgeS005G029082P00AtanDown = N3.frac (-1211455075) (17179869184) := by simp only [q11EdgeS005G029082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1211455075 : Int) * (-1211455075 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1467623398743255625 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G029082P00AtanDown * q11EdgeS005G029082P00AtanDown) = N3.frac (1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P00AtanDown ^ 2) = (q11EdgeS005G029082P00AtanDown * q11EdgeS005G029082P00AtanDown) := pow_two q11EdgeS005G029082P00AtanDown
  have hBridge10 : (q11EdgeS005G029082P00AtanDown ^ 2) = N3.frac (1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2153918440538705096442656424094140625 : Int) * (1467623398743255625 : Int) * (((1 * 2 ^ 204 : Nat) : Int) : Int) = (3161141102319187320882709726422743613102699299072265625 : Int) * ((1 * 2 ^ 136 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P00AtanP2 * (q11EdgeS005G029082P00AtanDown ^ 2)) = N3.frac (3161141102319187320882709726422743613102699299072265625) (((1 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3161141102319187320882709726422743613102699299072265625 : Int) * ((1 * 2 ^ 204 : Nat) : Int) = (3161141102319187320882709726422743613102699299072265625 : Int) * ((1 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P00AtanP2 * (q11EdgeS005G029082P00AtanDown ^ 2)) = q11EdgeS005G029082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P00AtanDown ^ 2) 2 q11EdgeS005G029082P00AtanP2 q11EdgeS005G029082P00AtanP3 q11EdgeS005G029082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fe3c46774b6dd4ef : q11EdgeS005G029082P00AtanP4 = N3.frac (4639364648492687282189835329814951335350496186648061680840112457275390625) (((1 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS005G029082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P00AtanP4_exact : (q11EdgeS005G029082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G029082P00AtanP4 := by
  have hBridge1 : q11EdgeS005G029082P00AtanP4 = N3.frac (4639364648492687282189835329814951335350496186648061680840112457275390625) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_fe3c46774b6dd4ef
  have hBridge2 : q11EdgeS005G029082P00AtanP3 = N3.frac (3161141102319187320882709726422743613102699299072265625) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_a7671d73dfb656e7
  have hBridge3 : q11EdgeS005G029082P00AtanDown = N3.frac (-1211455075) (17179869184) := by simp only [q11EdgeS005G029082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1211455075 : Int) * (-1211455075 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1467623398743255625 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G029082P00AtanDown * q11EdgeS005G029082P00AtanDown) = N3.frac (1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P00AtanDown ^ 2) = (q11EdgeS005G029082P00AtanDown * q11EdgeS005G029082P00AtanDown) := pow_two q11EdgeS005G029082P00AtanDown
  have hBridge10 : (q11EdgeS005G029082P00AtanDown ^ 2) = N3.frac (1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3161141102319187320882709726422743613102699299072265625 : Int) * (1467623398743255625 : Int) * (((1 * 2 ^ 272 : Nat) : Int) : Int) = (4639364648492687282189835329814951335350496186648061680840112457275390625 : Int) * ((1 * 2 ^ 204 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P00AtanP3 * (q11EdgeS005G029082P00AtanDown ^ 2)) = N3.frac (4639364648492687282189835329814951335350496186648061680840112457275390625) (((1 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4639364648492687282189835329814951335350496186648061680840112457275390625 : Int) * ((1 * 2 ^ 272 : Nat) : Int) = (4639364648492687282189835329814951335350496186648061680840112457275390625 : Int) * ((1 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P00AtanP3 * (q11EdgeS005G029082P00AtanDown ^ 2)) = q11EdgeS005G029082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P00AtanDown ^ 2) 3 q11EdgeS005G029082P00AtanP3 q11EdgeS005G029082P00AtanP4 q11EdgeS005G029082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7364433d0329be0f : q11EdgeS005G029082P00AtanP5 = N3.frac (6808840113430147158657168601657027016700425523534988151415379078880006920342350006103515625) (((1 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS005G029082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P00AtanP5_exact : (q11EdgeS005G029082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G029082P00AtanP5 := by
  have hBridge1 : q11EdgeS005G029082P00AtanP5 = N3.frac (6808840113430147158657168601657027016700425523534988151415379078880006920342350006103515625) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_7364433d0329be0f
  have hBridge2 : q11EdgeS005G029082P00AtanP4 = N3.frac (4639364648492687282189835329814951335350496186648061680840112457275390625) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_fe3c46774b6dd4ef
  have hBridge3 : q11EdgeS005G029082P00AtanDown = N3.frac (-1211455075) (17179869184) := by simp only [q11EdgeS005G029082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1211455075 : Int) * (-1211455075 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1467623398743255625 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G029082P00AtanDown * q11EdgeS005G029082P00AtanDown) = N3.frac (1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P00AtanDown ^ 2) = (q11EdgeS005G029082P00AtanDown * q11EdgeS005G029082P00AtanDown) := pow_two q11EdgeS005G029082P00AtanDown
  have hBridge10 : (q11EdgeS005G029082P00AtanDown ^ 2) = N3.frac (1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4639364648492687282189835329814951335350496186648061680840112457275390625 : Int) * (1467623398743255625 : Int) * (((1 * 2 ^ 340 : Nat) : Int) : Int) = (6808840113430147158657168601657027016700425523534988151415379078880006920342350006103515625 : Int) * ((1 * 2 ^ 272 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P00AtanP4 * (q11EdgeS005G029082P00AtanDown ^ 2)) = N3.frac (6808840113430147158657168601657027016700425523534988151415379078880006920342350006103515625) (((1 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6808840113430147158657168601657027016700425523534988151415379078880006920342350006103515625 : Int) * ((1 * 2 ^ 340 : Nat) : Int) = (6808840113430147158657168601657027016700425523534988151415379078880006920342350006103515625 : Int) * ((1 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P00AtanP4 * (q11EdgeS005G029082P00AtanDown ^ 2)) = q11EdgeS005G029082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P00AtanDown ^ 2) 4 q11EdgeS005G029082P00AtanP4 q11EdgeS005G029082P00AtanP5 q11EdgeS005G029082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3e158be78bb61ed8 : q11EdgeS005G029082P00AtanP6 = N3.frac (9992813068771766722661073820472502430582650905835908492930926981051818002581238882846340909063816070556640625) (((1 * 2 ^ 408 : Nat) : Int)) := by simp only [q11EdgeS005G029082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P00AtanP6_exact : (q11EdgeS005G029082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G029082P00AtanP6 := by
  have hBridge1 : q11EdgeS005G029082P00AtanP6 = N3.frac (9992813068771766722661073820472502430582650905835908492930926981051818002581238882846340909063816070556640625) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_3e158be78bb61ed8
  have hBridge2 : q11EdgeS005G029082P00AtanP5 = N3.frac (6808840113430147158657168601657027016700425523534988151415379078880006920342350006103515625) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_7364433d0329be0f
  have hBridge3 : q11EdgeS005G029082P00AtanDown = N3.frac (-1211455075) (17179869184) := by simp only [q11EdgeS005G029082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1211455075 : Int) * (-1211455075 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1467623398743255625 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G029082P00AtanDown * q11EdgeS005G029082P00AtanDown) = N3.frac (1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082P00AtanDown ^ 2) = (q11EdgeS005G029082P00AtanDown * q11EdgeS005G029082P00AtanDown) := pow_two q11EdgeS005G029082P00AtanDown
  have hBridge10 : (q11EdgeS005G029082P00AtanDown ^ 2) = N3.frac (1467623398743255625) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6808840113430147158657168601657027016700425523534988151415379078880006920342350006103515625 : Int) * (1467623398743255625 : Int) * (((1 * 2 ^ 408 : Nat) : Int) : Int) = (9992813068771766722661073820472502430582650905835908492930926981051818002581238882846340909063816070556640625 : Int) * ((1 * 2 ^ 340 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082P00AtanP5 * (q11EdgeS005G029082P00AtanDown ^ 2)) = N3.frac (9992813068771766722661073820472502430582650905835908492930926981051818002581238882846340909063816070556640625) (((1 * 2 ^ 408 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9992813068771766722661073820472502430582650905835908492930926981051818002581238882846340909063816070556640625 : Int) * ((1 * 2 ^ 408 : Nat) : Int) = (9992813068771766722661073820472502430582650905835908492930926981051818002581238882846340909063816070556640625 : Int) * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082P00AtanP5 * (q11EdgeS005G029082P00AtanDown ^ 2)) = q11EdgeS005G029082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082P00AtanDown ^ 2) 5 q11EdgeS005G029082P00AtanP5 q11EdgeS005G029082P00AtanP6 q11EdgeS005G029082P00AtanP5_exact hBridge19
def q11EdgeS005G029082P00AtanSeries : QI := ⟨((-7202841107643868759484104434421512689640861538817252446321039630538160644862806520211997096617052700006607251897538704691573694359852175 : Rat) / (9009 * 2 ^ 442)), ((-7202841107550798024177434110309865329307277724095880242216567228063568062762969452084890723408125845675030905857674624219464656801835889 : Rat) / (9009 * 2 ^ 442))⟩
def q11EdgeS005G029082P00AtanShifted : QI := ⟨((19185427369775775314323864467704860730799120826143467129253563762945831550447764594042794333617065158121585182838113579936512727925294069525483198275877 : Rat) / (4295825958251953125 * 2 ^ 442)), ((3837085473964030979861631893881559871707239514604046961730381627295205103503587639414994981082292539059380370857458999182845667818306413359325537384799 : Rat) / (859165191650390625 * 2 ^ 442))⟩
def q11EdgeS005G029082P00AtanPositive : QI := ⟨((19185427369775775314323864467704860730799120826143467129253563762945831550447764594042794333617065158121585182838113579936512727925294069525483198275877 : Rat) / (4295825958251953125 * 2 ^ 442)), ((3837085473964030979861631893881559871707239514604046961730381627295205103503587639414994981082292539059380370857458999182845667818306413359325537384799 : Rat) / (859165191650390625 * 2 ^ 442))⟩
def q11EdgeS005G029082P00AtanValue : QI := ⟨((-432380941625 : Rat) / 1099511627776), ((-432380941623 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_de1fce7fa2ddfa98 : q11EdgeS005G029082P00AtanSeries.lo = N3.frac (-7202841107643868759484104434421512689640861538817252446321039630538160644862806520211997096617052700006607251897538704691573694359852175) (((9009 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G029082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_40e4cfac2e38df71 : q11EdgeS005G029082P00AtanSeries.hi = N3.frac (-7202841107550798024177434110309865329307277724095880242216567228063568062762969452084890723408125845675030905857674624219464656801835889) (((9009 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G029082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P00AtanSeries_exact : atser q11EdgeS005G029082P00AtanRatio = q11EdgeS005G029082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G029082P00AtanRatio q11EdgeS005G029082P00AtanDown q11EdgeS005G029082P00AtanUp q11EdgeS005G029082P00AtanH0 q11EdgeS005G029082P00AtanP6 q11EdgeS005G029082P00AtanSeries
    q11EdgeS005G029082P00AtanDown_exact q11EdgeS005G029082P00AtanUp_exact q11EdgeS005G029082P00AtanH0_exact q11EdgeS005G029082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P00AtanDown = N3.frac (-1211455075) (17179869184) := by simp only [q11EdgeS005G029082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G029082P00AtanUp = N3.frac (-77533124799) (1099511627776) := by simp only [q11EdgeS005G029082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G029082P00AtanH0 = N3.frac (1549578076788744366057947935533399224571618432341644328528339839551846817219173774472065969449212831508393) (((693 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_2223803849896193
  have hBridge7 : q11EdgeS005G029082P00AtanP6 = N3.frac (9992813068771766722661073820472502430582650905835908492930926981051818002581238882846340909063816070556640625) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_3e158be78bb61ed8
  have hInt8 : 0 < (17179869184 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-1211455075 : Int) * 1 < (0 : Int) * 17179869184 := by decide +kernel
  have hBridge11 : q11EdgeS005G029082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-1211455075 : Int) * (1549578076788744366057947935533399224571618432341644328528339839551846817219173774472065969449212831508393 : Int) * (((693 * 2 ^ 374 : Nat) : Int) : Int) = (-1877244225234464065138558770587709322608351850823829155640624579949770552342765456391089764424043839485962604944475 : Int) * 17179869184 * ((693 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G029082P00AtanDown * q11EdgeS005G029082P00AtanH0) = N3.frac (-1877244225234464065138558770587709322608351850823829155640624579949770552342765456391089764424043839485962604944475) (((693 * 2 ^ 374 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G029082P00AtanDown) = N3.frac (1211455075) (17179869184) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-1211455075) (17179869184))
  have hInt18 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1211455075 : Int) * (9992813068771766722661073820472502430582650905835908492930926981051818002581238882846340909063816070556640625 : Int) * (((1 * 2 ^ 442 : Nat) : Int) : Int) = (12105844105689880812883875384761051967479187646828258460996773115649653757203404944411530139465473477542400360107421875 : Int) * 17179869184 * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G029082P00AtanDown) * q11EdgeS005G029082P00AtanP6) = N3.frac (12105844105689880812883875384761051967479187646828258460996773115649653757203404944411530139465473477542400360107421875) (((1 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (12105844105689880812883875384761051967479187646828258460996773115649653757203404944411530139465473477542400360107421875 : Int) * 1 * (((13 * 2 ^ 442 : Nat) : Int) : Int) = (12105844105689880812883875384761051967479187646828258460996773115649653757203404944411530139465473477542400360107421875 : Int) * ((1 * 2 ^ 442 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G029082P00AtanDown) * q11EdgeS005G029082P00AtanP6) / (13 : Rat)) = N3.frac (12105844105689880812883875384761051967479187646828258460996773115649653757203404944411530139465473477542400360107421875) (((13 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-1877244225234464065138558770587709322608351850823829155640624579949770552342765456391089764424043839485962604944475 : Int) * ((13 * 2 ^ 442 : Nat) : Int) - (12105844105689880812883875384761051967479187646828258460996773115649653757203404944411530139465473477542400360107421875 : Int) * ((693 * 2 ^ 374 : Nat) : Int)) * (((9009 * 2 ^ 442 : Nat) : Int) : Int) = (-7202841107643868759484104434421512689640861538817252446321039630538160644862806520211997096617052700006607251897538704691573694359852175 : Int) * ((693 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G029082P00AtanDown * q11EdgeS005G029082P00AtanH0) - (((-q11EdgeS005G029082P00AtanDown) * q11EdgeS005G029082P00AtanP6) / (13 : Rat))) = N3.frac (-7202841107643868759484104434421512689640861538817252446321039630538160644862806520211997096617052700006607251897538704691573694359852175) (((9009 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-1877244225234464065138558770587709322608351850823829155640624579949770552342765456391089764424043839485962604944475 : Int) * ((13 * 2 ^ 442 : Nat) : Int) + (12105844105689880812883875384761051967479187646828258460996773115649653757203404944411530139465473477542400360107421875 : Int) * ((693 * 2 ^ 374 : Nat) : Int)) * (((9009 * 2 ^ 442 : Nat) : Int) : Int) = (-7202841107643851980784173948246706032589578259999225520166961126571933703335268229791889612697799745625833952751298830924674585473133425 : Int) * ((693 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G029082P00AtanDown * q11EdgeS005G029082P00AtanH0) + (((-q11EdgeS005G029082P00AtanDown) * q11EdgeS005G029082P00AtanP6) / (13 : Rat))) = N3.frac (-7202841107643851980784173948246706032589578259999225520166961126571933703335268229791889612697799745625833952751298830924674585473133425) (((9009 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-77533124799 : Int) * 17179869184 - (-1211455075 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := by decide +kernel
  have hBridge44 : (q11EdgeS005G029082P00AtanUp - q11EdgeS005G029082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((9009 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-7202841107643851980784173948246706032589578259999225520166961126571933703335268229791889612697799745625833952751298830924674585473133425 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 442 : Nat) : Int)) * (((9009 * 2 ^ 442 : Nat) : Int) : Int) = (-7202841107550798024177434110309865329307277724095880242216567228063568062762969452084890723408125845675030905857674624219464656801835889 : Int) * ((9009 * 2 ^ 442 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G029082P00AtanDown * q11EdgeS005G029082P00AtanH0) + (((-q11EdgeS005G029082P00AtanDown) * q11EdgeS005G029082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G029082P00AtanUp - q11EdgeS005G029082P00AtanDown)) = N3.frac (-7202841107550798024177434110309865329307277724095880242216567228063568062762969452084890723408125845675030905857674624219464656801835889) (((9009 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G029082P00AtanSeries.lo = N3.frac (-7202841107643868759484104434421512689640861538817252446321039630538160644862806520211997096617052700006607251897538704691573694359852175) (((9009 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_de1fce7fa2ddfa98
  have hBridge53 : q11EdgeS005G029082P00AtanSeries.hi = N3.frac (-7202841107550798024177434110309865329307277724095880242216567228063568062762969452084890723408125845675030905857674624219464656801835889) (((9009 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_40e4cfac2e38df71
  have hInt54 : (((9009 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-7202841107643868759484104434421512689640861538817252446321039630538160644862806520211997096617052700006607251897538704691573694359852175 : Int) * ((9009 * 2 ^ 442 : Nat) : Int) = (-7202841107643868759484104434421512689640861538817252446321039630538160644862806520211997096617052700006607251897538704691573694359852175 : Int) * ((9009 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G029082P00AtanDown * q11EdgeS005G029082P00AtanH0) - (((-q11EdgeS005G029082P00AtanDown) * q11EdgeS005G029082P00AtanP6) / (13 : Rat))) = q11EdgeS005G029082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-7202841107550798024177434110309865329307277724095880242216567228063568062762969452084890723408125845675030905857674624219464656801835889 : Int) * ((9009 * 2 ^ 442 : Nat) : Int) = (-7202841107550798024177434110309865329307277724095880242216567228063568062762969452084890723408125845675030905857674624219464656801835889 : Int) * ((9009 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G029082P00AtanDown * q11EdgeS005G029082P00AtanH0) + (((-q11EdgeS005G029082P00AtanDown) * q11EdgeS005G029082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G029082P00AtanUp - q11EdgeS005G029082P00AtanDown)) = q11EdgeS005G029082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_0f2f89ae8ec57c9f : q11EdgeS005G029082P00AtanShifted.lo = N3.frac (19185427369775775314323864467704860730799120826143467129253563762945831550447764594042794333617065158121585182838113579936512727925294069525483198275877) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G029082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_726c2db1a1046657 : q11EdgeS005G029082P00AtanShifted.hi = N3.frac (3837085473964030979861631893881559871707239514604046961730381627295205103503587639414994981082292539059380370857458999182845667818306413359325537384799) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G029082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P00AtanShifted_exact : atanS q11EdgeS005G029082P00AtanReduced = q11EdgeS005G029082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G029082P00AtanReduced q11EdgeS005G029082P00AtanRatio q11EdgeS005G029082P00AtanIndex q11EdgeS005G029082P00AtanSeries q11EdgeS005G029082P00AtanShifted
    q11EdgeS005G029082P00AtanIndex_exact q11EdgeS005G029082P00AtanRatio_exact q11EdgeS005G029082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G029082P00AtanSeries.lo = N3.frac (-7202841107643868759484104434421512689640861538817252446321039630538160644862806520211997096617052700006607251897538704691573694359852175) (((9009 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_de1fce7fa2ddfa98
  have hBridge9 : q11EdgeS005G029082P00AtanSeries.hi = N3.frac (-7202841107550798024177434110309865329307277724095880242216567228063568062762969452084890723408125845675030905857674624219464656801835889) (((9009 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_40e4cfac2e38df71
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((9009 * 2 ^ 442 : Nat) : Int) + (-7202841107643868759484104434421512689640861538817252446321039630538160644862806520211997096617052700006607251897538704691573694359852175 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) = (19185427369775775314323864467704860730799120826143467129253563762945831550447764594042794333617065158121585182838113579936512727925294069525483198275877 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G029082P00AtanSeries.lo) = N3.frac (19185427369775775314323864467704860730799120826143467129253563762945831550447764594042794333617065158121585182838113579936512727925294069525483198275877) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((9009 * 2 ^ 442 : Nat) : Int) + (-7202841107550798024177434110309865329307277724095880242216567228063568062762969452084890723408125845675030905857674624219464656801835889 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) = (3837085473964030979861631893881559871707239514604046961730381627295205103503587639414994981082292539059380370857458999182845667818306413359325537384799 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G029082P00AtanSeries.hi) = N3.frac (3837085473964030979861631893881559871707239514604046961730381627295205103503587639414994981082292539059380370857458999182845667818306413359325537384799) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G029082P00AtanShifted.lo = N3.frac (19185427369775775314323864467704860730799120826143467129253563762945831550447764594042794333617065158121585182838113579936512727925294069525483198275877) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_0f2f89ae8ec57c9f
  have hBridge21 : q11EdgeS005G029082P00AtanShifted.hi = N3.frac (3837085473964030979861631893881559871707239514604046961730381627295205103503587639414994981082292539059380370857458999182845667818306413359325537384799) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_726c2db1a1046657
  have hInt22 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (19185427369775775314323864467704860730799120826143467129253563762945831550447764594042794333617065158121585182838113579936512727925294069525483198275877 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) = (19185427369775775314323864467704860730799120826143467129253563762945831550447764594042794333617065158121585182838113579936512727925294069525483198275877 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G029082P00AtanSeries.lo) = q11EdgeS005G029082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (3837085473964030979861631893881559871707239514604046961730381627295205103503587639414994981082292539059380370857458999182845667818306413359325537384799 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) = (3837085473964030979861631893881559871707239514604046961730381627295205103503587639414994981082292539059380370857458999182845667818306413359325537384799 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G029082P00AtanSeries.hi) = q11EdgeS005G029082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G029082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_290a930e47cf808c : q11EdgeS005G029082P00AtanPositive.lo = N3.frac (19185427369775775314323864467704860730799120826143467129253563762945831550447764594042794333617065158121585182838113579936512727925294069525483198275877) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G029082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_894200282af7e8d0 : q11EdgeS005G029082P00AtanPositive.hi = N3.frac (3837085473964030979861631893881559871707239514604046961730381627295205103503587639414994981082292539059380370857458999182845667818306413359325537384799) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G029082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082P00AtanPositive_exact : atanP q11EdgeS005G029082P00AtanMagnitude = q11EdgeS005G029082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G029082P00AtanMagnitude q11EdgeS005G029082P00AtanReduced q11EdgeS005G029082P00AtanShifted q11EdgeS005G029082P00AtanPositive
    q11EdgeS005G029082P00AtanReduced_exact q11EdgeS005G029082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P00AtanMagnitude = N3.frac (50061747454228721) (120672294250000000) := by simp only [q11EdgeS005G029082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (120672294250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (50061747454228721 : Int) * 1 ≤ (1 : Int) * 120672294250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G029082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G029082P00AtanShifted.lo = N3.frac (19185427369775775314323864467704860730799120826143467129253563762945831550447764594042794333617065158121585182838113579936512727925294069525483198275877) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_0f2f89ae8ec57c9f
  have hBridge10 : q11EdgeS005G029082P00AtanShifted.hi = N3.frac (3837085473964030979861631893881559871707239514604046961730381627295205103503587639414994981082292539059380370857458999182845667818306413359325537384799) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_726c2db1a1046657
  have hBridge11 : q11EdgeS005G029082P00AtanPositive.lo = N3.frac (19185427369775775314323864467704860730799120826143467129253563762945831550447764594042794333617065158121585182838113579936512727925294069525483198275877) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_290a930e47cf808c
  have hBridge12 : q11EdgeS005G029082P00AtanPositive.hi = N3.frac (3837085473964030979861631893881559871707239514604046961730381627295205103503587639414994981082292539059380370857458999182845667818306413359325537384799) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_894200282af7e8d0
  have hInt13 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (19185427369775775314323864467704860730799120826143467129253563762945831550447764594042794333617065158121585182838113579936512727925294069525483198275877 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) = (19185427369775775314323864467704860730799120826143467129253563762945831550447764594042794333617065158121585182838113579936512727925294069525483198275877 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G029082P00AtanShifted.lo = q11EdgeS005G029082P00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (3837085473964030979861631893881559871707239514604046961730381627295205103503587639414994981082292539059380370857458999182845667818306413359325537384799 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) = (3837085473964030979861631893881559871707239514604046961730381627295205103503587639414994981082292539059380370857458999182845667818306413359325537384799 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G029082P00AtanShifted.hi = q11EdgeS005G029082P00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G029082P00AtanValue_exact : atanI q11EdgeS005G029082P00AtanArgument = q11EdgeS005G029082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G029082P00AtanArgument q11EdgeS005G029082P00AtanMagnitude q11EdgeS005G029082P00AtanPositive q11EdgeS005G029082P00AtanValue
    q11EdgeS005G029082P00AtanMagnitude_exact q11EdgeS005G029082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P00AtanArgument = N3.frac (-50061747454228721) (120672294250000000) := by simp only [q11EdgeS005G029082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (120672294250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-50061747454228721 : Int) * 1 < (0 : Int) * 120672294250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G029082P00AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G029082P00AtanPositive.lo = N3.frac (19185427369775775314323864467704860730799120826143467129253563762945831550447764594042794333617065158121585182838113579936512727925294069525483198275877) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_290a930e47cf808c
  have hBridge10 : q11EdgeS005G029082P00AtanPositive.hi = N3.frac (3837085473964030979861631893881559871707239514604046961730381627295205103503587639414994981082292539059380370857458999182845667818306413359325537384799) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_894200282af7e8d0
  have hBridge11 : (-q11EdgeS005G029082P00AtanPositive.hi) = N3.frac (-3837085473964030979861631893881559871707239514604046961730381627295205103503587639414994981082292539059380370857458999182845667818306413359325537384799) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (3837085473964030979861631893881559871707239514604046961730381627295205103503587639414994981082292539059380370857458999182845667818306413359325537384799) (((859165191650390625 * 2 ^ 442 : Nat) : Int)))
  have hInt12 : 0 < ((859165191650390625 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt13 : (-432380941625 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) ≤ (-3837085473964030979861631893881559871707239514604046961730381627295205103503587639414994981082292539059380370857458999182845667818306413359325537384799 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8491731374537474335396716324076645780987042308329534465756839770844978534274876265547985208420848010002272293821919940035356189347666000553709431422976 rfl
  have hInt14 : (-3837085473964030979861631893881559871707239514604046961730381627295205103503587639414994981082292539059380370857458999182845667818306413359325537384799 : Int) * 1099511627776 < ((-432380941625 : Int)+1) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1265683185749408895049351404417510892551575508881688786473961222028897779014530468032924723060477559950617323190300676608092321525933999446290568577023 rfl
  have hBridge15 : (rdn (-q11EdgeS005G029082P00AtanPositive.hi)) = N3.frac (-432380941625) 1099511627776 := root129_rdn_cert (-432380941625 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G029082P00AtanPositive.lo) = N3.frac (-19185427369775775314323864467704860730799120826143467129253563762945831550447764594042794333617065158121585182838113579936512727925294069525483198275877) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (19185427369775775314323864467704860730799120826143467129253563762945831550447764594042794333617065158121585182838113579936512727925294069525483198275877) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-432380941623 : Int)-1) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) < (-19185427369775775314323864467704860730799120826143467129253563762945831550447764594042794333617065158121585182838113579936512727925294069525483198275877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 42467453797358480242931985563733402843555677708251278527224730108197030993747057464255845681575518713606556928435162792356560506188652750751923016040447 rfl
  have hInt19 : (-19185427369775775314323864467704860730799120826143467129253563762945831550447764594042794333617065158121585182838113579936512727925294069525483198275877 : Int) * 1099511627776 ≤ (-432380941623 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6319619004075935909298353078737380524137411377804837733929274856172350572699976203648703975831109136157891156625940290860682048179347249248076983959552 rfl
  have hBridge20 : (rup (-q11EdgeS005G029082P00AtanPositive.lo)) = N3.frac (-432380941623) 1099511627776 := root129_rup_cert (-432380941623 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G029082P00AtanValue.lo = N3.frac (-432380941625) (1099511627776) := by simp only [q11EdgeS005G029082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G029082P00AtanValue.hi = N3.frac (-432380941623) (1099511627776) := by simp only [q11EdgeS005G029082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-432380941625 : Int) * 1099511627776 = (-432380941625 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G029082P00AtanPositive.hi)) = q11EdgeS005G029082P00AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-432380941623 : Int) * 1099511627776 = (-432380941623 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G029082P00AtanPositive.lo)) = q11EdgeS005G029082P00AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G029082P00 : EV := ⟨⟨((17528939557 : Rat) / 137438953472), ((140231516465 : Rat) / 1099511627776)⟩, ⟨((-541670868723 : Rat) / 1099511627776), ((-1083341737387 : Rat) / 2199023255552)⟩, ⟨((-432380941625 : Rat) / 1099511627776), ((-432380941623 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G029082P00AtU_exact : edge q11EdgeS005G029082P00U q11EdgeS005G029082Y = q11EdgeS005G029082P00 := by
  refine q11Edge082_exact q11EdgeS005G029082P00U q11EdgeS005G029082Y q11EdgeS005G029082P00LogArgument q11EdgeS005G029082P00AtanArgument q11EdgeS005G029082P00LogValue q11EdgeS005G029082P00AtanValue q11EdgeS005G029082P00
    q11EdgeS005G029082P00LogArgument_exact q11EdgeS005G029082P00AtanArgument_exact q11EdgeS005G029082P00LogValue_exact q11EdgeS005G029082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082P00U = N3.frac (-450555727088058489) (1924364635402445000) := by simp only [q11EdgeS005G029082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-450555727088058489 : Int) * 1 < (0 : Int) * 1924364635402445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G029082P00U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (384872927080489 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 384872927080489 ≤ (217210129650000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G029082P00LogValue.lo = N3.frac (-541670868723) (549755813888) := by simp only [q11EdgeS005G029082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G029082P00LogValue.hi = N3.frac (-1083341737387) (1099511627776) := by simp only [q11EdgeS005G029082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-541670868723 : Int) * (1099511627776 : Int) = (-541670868723 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P00LogValue.lo) = N3.frac (-541670868723) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-1083341737387 : Int) * (2199023255552 : Int) = (-1083341737387 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P00LogValue.hi) = N3.frac (-1083341737387) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G029082P00AtanValue.lo = N3.frac (-432380941625) (1099511627776) := by simp only [q11EdgeS005G029082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G029082P00AtanValue.hi = N3.frac (-432380941623) (1099511627776) := by simp only [q11EdgeS005G029082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-1083341737387 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3282364992939 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P00LogValue.hi) - (1 : Rat)) = N3.frac (-3282364992939) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (4231722585411822117600624640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-450555727088058489 : Int) * (-3282364992939 : Int) * (4231722585411822117600624640000 : Int) = (1478888345962021113277704009171 : Int) * 1924364635402445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P00LogValue.hi) - (1 : Rat))) = N3.frac (1478888345962021113277704009171) (4231722585411822117600624640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (217210129650000 : Int) * (-432380941625 : Int) * (26448266158823888235003904 : Int) = (-5869845024284708230078125 : Int) * 384872927080489 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G029082Y * q11EdgeS005G029082P00AtanValue.lo) = N3.frac (-5869845024284708230078125) (26448266158823888235003904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4231722585411822117600624640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (4231722585411822117600624640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1478888345962021113277704009171 : Int) * 26448266158823888235003904 + (-5869845024284708230078125 : Int) * 4231722585411822117600624640000) * (4231722585411822117600624640000 : Int) = (539713142076467796465204009171 : Int) * 4231722585411822117600624640000 * 26448266158823888235003904 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P00AtanValue.lo)) = N3.frac (539713142076467796465204009171) (4231722585411822117600624640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-541670868723 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1641182496499 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P00LogValue.lo) - (1 : Rat)) = N3.frac (-1641182496499) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2115861292705911058800312320000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-450555727088058489 : Int) * (-1641182496499 : Int) * (2115861292705911058800312320000 : Int) = (739444172994301950587949730011 : Int) * 1924364635402445000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P00LogValue.lo) - (1 : Rat))) = N3.frac (739444172994301950587949730011) (2115861292705911058800312320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (217210129650000 : Int) * (-432380941623 : Int) * (26448266158823888235003904 : Int) = (-5869845024257556963871875 : Int) * 384872927080489 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G029082Y * q11EdgeS005G029082P00AtanValue.hi) = N3.frac (-5869845024257556963871875) (26448266158823888235003904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2115861292705911058800312320000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (2115861292705911058800312320000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((739444172994301950587949730011 : Int) * 26448266158823888235003904 + (-5869845024257556963871875 : Int) * 2115861292705911058800312320000) * (2115861292705911058800312320000 : Int) = (269856571053697393478199730011 : Int) * 2115861292705911058800312320000 * 26448266158823888235003904 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P00AtanValue.hi)) = N3.frac (269856571053697393478199730011) (2115861292705911058800312320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4231722585411822117600624640000 : Nat) := by decide +kernel
  have hInt79 : (140231516456 : Int) * 4231722585411822117600624640000 ≤ (539713142076467796465204009171 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (539713142076467796465204009171 : Int) * 1099511627776 < ((140231516456 : Int)+1) * 4231722585411822117600624640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P00AtanValue.lo))) = N3.frac (140231516456) 1099511627776 := root129_rdn_cert (140231516456 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2115861292705911058800312320000 : Nat) := by decide +kernel
  have hInt83 : ((140231516465 : Int)-1) * 2115861292705911058800312320000 < (269856571053697393478199730011 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (269856571053697393478199730011 : Int) * 1099511627776 ≤ (140231516465 : Int) * 2115861292705911058800312320000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P00AtanValue.hi))) = N3.frac (140231516465) 1099511627776 := root129_rup_cert (140231516465 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G029082P00.g.lo = N3.frac (17528939557) (137438953472) := by simp only [q11EdgeS005G029082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (140231516456 : Int) * 137438953472 = (17528939557 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P00AtanValue.lo))) = q11EdgeS005G029082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G029082P00.g.hi = N3.frac (140231516465) (1099511627776) := by simp only [q11EdgeS005G029082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (140231516465 : Int) * 1099511627776 = (140231516465 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082P00AtanValue.hi))) = q11EdgeS005G029082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G029082P00.l.lo = N3.frac (-541670868723) (1099511627776) := by simp only [q11EdgeS005G029082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-541670868723 : Int) * 1099511627776 = (-541670868723 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P00LogValue.lo) = q11EdgeS005G029082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G029082P00.l.hi = N3.frac (-1083341737387) (2199023255552) := by simp only [q11EdgeS005G029082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-1083341737387 : Int) * 2199023255552 = (-1083341737387 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082P00LogValue.hi) = q11EdgeS005G029082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G029082P00.a.lo = N3.frac (-432380941625) (1099511627776) := by simp only [q11EdgeS005G029082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-432380941625 : Int) * 1099511627776 = (-432380941625 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G029082P00AtanValue.lo = q11EdgeS005G029082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G029082P00.a.hi = N3.frac (-432380941623) (1099511627776) := by simp only [q11EdgeS005G029082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-432380941623 : Int) * 1099511627776 = (-432380941623 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G029082P00AtanValue.hi = q11EdgeS005G029082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G029082P00_exact : edge (q11EdgeS005G029082X - pinnedEdge 0) q11EdgeS005G029082Y = q11EdgeS005G029082P00 := by
  rw [q11EdgeS005G029082P00U_exact]
  exact q11EdgeS005G029082P00AtU_exact

end Li2Lean.P0.Q11Data
end
