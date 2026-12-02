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

def q11EdgeS005G029082F00U : Rat := ((992717749463775261 : Rat) / 1924364635402445000)
def q11EdgeS005G029082F00LogArgument : Rat := ((2164994540664668095561202470715618121 : Rat) / 3703179249987585076227111978025000000)
def q11EdgeS005G029082F00AtanArgument : Rat := ((330905916487925087 : Rat) / 362016882750000000)
theorem q11EdgeS005G029082F00U_exact : q11EdgeS005G029082X + frequencyEdge 0 = q11EdgeS005G029082F00U := by
  have hBridge1 : q11EdgeS005G029082X = N3.frac (30535431762552761) (1924364635402445000) := by simp only [q11EdgeS005G029082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((30535431762552761 : Int) * 2 + (1 : Int) * 1924364635402445000) * (1924364635402445000 : Int) = (992717749463775261 : Int) * 1924364635402445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G029082X + frequencyEdge 0) = N3.frac (992717749463775261) (1924364635402445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G029082F00U = N3.frac (992717749463775261) (1924364635402445000) := by simp only [q11EdgeS005G029082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (992717749463775261 : Int) * 1924364635402445000 = (992717749463775261 : Int) * 1924364635402445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G029082X + frequencyEdge 0) = q11EdgeS005G029082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G029082F00LogArgument_exact : q11EdgeS005G029082F00U ^ 2 + q11EdgeS005G029082Y ^ 2 = q11EdgeS005G029082F00LogArgument := by
  have hBridge1 : q11EdgeS005G029082F00U = N3.frac (992717749463775261) (1924364635402445000) := by simp only [q11EdgeS005G029082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (992717749463775261 : Int) * (992717749463775261 : Int) * (3703179249987585076227111978025000000 : Int) = (985488530100422867498702470715618121 : Int) * 1924364635402445000 * 1924364635402445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082F00U * q11EdgeS005G029082F00U) = N3.frac (985488530100422867498702470715618121) (3703179249987585076227111978025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F00U ^ 2) = (q11EdgeS005G029082F00U * q11EdgeS005G029082F00U) := pow_two q11EdgeS005G029082F00U
  have hBridge8 : (q11EdgeS005G029082F00U ^ 2) = N3.frac (985488530100422867498702470715618121) (3703179249987585076227111978025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((985488530100422867498702470715618121 : Int) * 148127169999503403049084479121 + (47180240422569809122500000000 : Int) * 3703179249987585076227111978025000000) * (3703179249987585076227111978025000000 : Int) = (2164994540664668095561202470715618121 : Int) * 3703179249987585076227111978025000000 * 148127169999503403049084479121 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G029082F00U ^ 2) + (q11EdgeS005G029082Y ^ 2)) = N3.frac (2164994540664668095561202470715618121) (3703179249987585076227111978025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G029082F00LogArgument = N3.frac (2164994540664668095561202470715618121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2164994540664668095561202470715618121 : Int) * 3703179249987585076227111978025000000 = (2164994540664668095561202470715618121 : Int) * 3703179249987585076227111978025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G029082F00U ^ 2) + (q11EdgeS005G029082Y ^ 2)) = q11EdgeS005G029082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G029082F00AtanArgument_exact : q11EdgeS005G029082F00U / q11EdgeS005G029082Y = q11EdgeS005G029082F00AtanArgument := by
  have hBridge1 : q11EdgeS005G029082F00U = N3.frac (992717749463775261) (1924364635402445000) := by simp only [q11EdgeS005G029082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082Y = N3.frac (217210129650000) (384872927080489) := by simp only [q11EdgeS005G029082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (362016882750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (217210129650000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (992717749463775261 : Int) * 384872927080489 * (362016882750000000 : Int) = (330905916487925087 : Int) * 1924364635402445000 * (217210129650000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082F00U / q11EdgeS005G029082Y) = N3.frac (330905916487925087) (362016882750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G029082F00AtanArgument = N3.frac (330905916487925087) (362016882750000000) := by simp only [q11EdgeS005G029082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (362016882750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (362016882750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (330905916487925087 : Int) * 362016882750000000 = (330905916487925087 : Int) * 362016882750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G029082F00U / q11EdgeS005G029082Y) = q11EdgeS005G029082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G029082F00LogK : Int := -1
def q11EdgeS005G029082F00LogDown : Rat := ((1285617849333 : Rat) / 1099511627776)
def q11EdgeS005G029082F00LogUp : Rat := ((642808924667 : Rat) / 549755813888)
def q11EdgeS005G029082F00LogY : Rat := ((186106221557 : Rat) / 2385129477109)
theorem q11EdgeS005G029082F00LogK_exact : logRed q11EdgeS005G029082F00LogArgument = q11EdgeS005G029082F00LogK := by
  have hBridge1 : q11EdgeS005G029082F00LogArgument = N3.frac (2164994540664668095561202470715618121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3703179249987585076227111978025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-949698786739990767908483111838451719 : Int) * 2164994540664668095561202470715618121 + (555223646971674934548627539470312828 : Int) * 3703179249987585076227111978025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G029082F00LogArgument.num = (2164994540664668095561202470715618121 : Int) ∧ q11EdgeS005G029082F00LogArgument.den = (3703179249987585076227111978025000000 : Nat) := N3.canonical hInt2 (-949698786739990767908483111838451719) (555223646971674934548627539470312828) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 120 ≤ 2164994540664668095561202470715618121 := by decide +kernel
  have hInt6 : (2164994540664668095561202470715618121 : Nat) < 2 ^ (120 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 2164994540664668095561202470715618121 = 120 := N3.log2 hInt5 hInt6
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
  have hInt22 : (2164994540664668095561202470715618121 : Int) * 2 * (1851589624993792538113555989012500000 : Int) = (2164994540664668095561202470715618121 : Int) * 3703179249987585076227111978025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G029082F00LogArgument / pow2z (-1 : Int)) = N3.frac (2164994540664668095561202470715618121) (1851589624993792538113555989012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt42 : (2164994540664668095561202470715618121 : Int) * 3 ≤ (4 : Int) * 1851589624993792538113555989012500000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G029082F00LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (1851589624993792538113555989012500000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 1851589624993792538113555989012500000 ≤ (2164994540664668095561202470715618121 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G029082F00LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (120 : Int) - 121 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G029082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G029082F00LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2164994540664668095561202470715618121 : Int) - (Nat.log2 3703179249987585076227111978025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G029082F00LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS005G029082F00LogDown_exact : rdn (q11EdgeS005G029082F00LogArgument / pow2z q11EdgeS005G029082F00LogK) = q11EdgeS005G029082F00LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G029082F00LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G029082F00LogK]
  have hBridge9 : pow2z q11EdgeS005G029082F00LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G029082F00LogArgument = N3.frac (2164994540664668095561202470715618121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1851589624993792538113555989012500000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2164994540664668095561202470715618121 : Int) * 2 * (1851589624993792538113555989012500000 : Int) = (2164994540664668095561202470715618121 : Int) * 3703179249987585076227111978025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G029082F00LogArgument / pow2z q11EdgeS005G029082F00LogK) = N3.frac (2164994540664668095561202470715618121) (1851589624993792538113555989012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (1851589624993792538113555989012500000 : Nat) := by decide +kernel
  have hInt18 : (1285617849333 : Int) * 1851589624993792538113555989012500000 ≤ (2164994540664668095561202470715618121 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (2164994540664668095561202470715618121 : Int) * 1099511627776 < ((1285617849333 : Int)+1) * 1851589624993792538113555989012500000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G029082F00LogArgument / pow2z q11EdgeS005G029082F00LogK)) = N3.frac (1285617849333) 1099511627776 := root129_rdn_cert (1285617849333 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G029082F00LogDown = N3.frac (1285617849333) (1099511627776) := by simp only [q11EdgeS005G029082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1285617849333 : Int) * 1099511627776 = (1285617849333 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G029082F00LogArgument / pow2z q11EdgeS005G029082F00LogK)) = q11EdgeS005G029082F00LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G029082F00LogUp_exact : rup (q11EdgeS005G029082F00LogArgument / pow2z q11EdgeS005G029082F00LogK) = q11EdgeS005G029082F00LogUp := by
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
  have hBridge15 : pow2z q11EdgeS005G029082F00LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G029082F00LogK]
  have hBridge16 : pow2z q11EdgeS005G029082F00LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G029082F00LogArgument = N3.frac (2164994540664668095561202470715618121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (3703179249987585076227111978025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1851589624993792538113555989012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2164994540664668095561202470715618121 : Int) * 2 * (1851589624993792538113555989012500000 : Int) = (2164994540664668095561202470715618121 : Int) * 3703179249987585076227111978025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G029082F00LogArgument / pow2z q11EdgeS005G029082F00LogK) = N3.frac (2164994540664668095561202470715618121) (1851589624993792538113555989012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (1851589624993792538113555989012500000 : Nat) := by decide +kernel
  have hInt25 : ((1285617849334 : Int)-1) * 1851589624993792538113555989012500000 < (2164994540664668095561202470715618121 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (2164994540664668095561202470715618121 : Int) * 1099511627776 ≤ (1285617849334 : Int) * 1851589624993792538113555989012500000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G029082F00LogArgument / pow2z q11EdgeS005G029082F00LogK)) = N3.frac (1285617849334) 1099511627776 := root129_rup_cert (1285617849334 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G029082F00LogUp = N3.frac (642808924667) (549755813888) := by simp only [q11EdgeS005G029082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1285617849334 : Int) * 549755813888 = (642808924667 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G029082F00LogArgument / pow2z q11EdgeS005G029082F00LogK)) = q11EdgeS005G029082F00LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G029082F00LogY_exact : logCoordinate q11EdgeS005G029082F00LogDown = q11EdgeS005G029082F00LogY := by
  have hBridge1 : q11EdgeS005G029082F00LogDown = N3.frac (1285617849333) (1099511627776) := by simp only [q11EdgeS005G029082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1285617849333 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (186106221557 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G029082F00LogDown - (1 : Rat)) = N3.frac (186106221557) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1285617849333 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2385129477109 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G029082F00LogDown + (1 : Rat)) = N3.frac (2385129477109) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2385129477109 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2385129477109 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (186106221557 : Int) * 1099511627776 * (2385129477109 : Int) = (186106221557 : Int) * 1099511627776 * (2385129477109 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G029082F00LogDown - (1 : Rat)) / (q11EdgeS005G029082F00LogDown + (1 : Rat))) = N3.frac (186106221557) (2385129477109) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G029082F00LogDown = ((q11EdgeS005G029082F00LogDown - (1 : Rat)) / (q11EdgeS005G029082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G029082F00LogDown = N3.frac (186106221557) (2385129477109) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G029082F00LogY = N3.frac (186106221557) (2385129477109) := by simp only [q11EdgeS005G029082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2385129477109 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2385129477109 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (186106221557 : Int) * 2385129477109 = (186106221557 : Int) * 2385129477109 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G029082F00LogDown = q11EdgeS005G029082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G029082F00LogH0 : Rat := ((20687430206306167100784388747606487229794051000579616334984278075075490417472843085201296361496551971849355666754390540425079948 : Rat) / 20645377888494511564680422636648932911501151748625614672354956375888070226064081270442267452608517280076047751018013050458034465)
def q11EdgeS005G029082F00LogH1 : Rat := ((1214138286024522459154089604245124428625302649351459732663452238845932484162102271958850464675515339267 : Rat) / 3629099846525952042543664180440952192002904084361784690360236795503205833945754485655087727892517516265)
def q11EdgeS005G029082F00LogH2 : Rat := ((128144068627592932162621048273074614901008630055175134733589811093230307323488 : Rat) / 637932895546291657935290706998822372959081734774152443689456579288190958734065)
def q11EdgeS005G029082F00LogH3 : Rat := ((3219177460319689373609766671705739875742745380148415 : Rat) / 22427510756401320988232609475278674469821183941681573)
def q11EdgeS005G029082F00LogH4 : Rat := ((62888988579636777848514932 : Rat) / 563195419634850923744790219)
def q11EdgeS005G029082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G029082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G029082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G029082F00LogP1 : Rat := ((34635525702223171504249 : Rat) / 5688842622574251754997881)
def q11EdgeS005G029082F00LogP2 : Rat := ((1199619640669361917546790288935904761425054001 : Rat) / 32362930384417490603510258983086110346062314490161)
def q11EdgeS005G029082F00LogP3 : Rat := ((41549456897295410098866686196429447891585207205526464472279225950249 : Rat) / 184107617762277534757659655699515836351827340483160878409655578438150348841)
def q11EdgeS005G029082F00LogP4 : Rat := ((1439087282279689005562425875799488187247240157868773088832030691702771823616668425766108001 : Rat) / 1047359263066652826130927613402872205484243602990414052052016391198616402293147037707096025365805921)
def q11EdgeS005G029082F00LogP5 : Rat := ((49843544553140660978256185864034306418822908140682700625953062507502886033477173407313257505271426814825364396249 : Rat) / 5958262016881532919099689072625954664213896608549960944402584812666109733351827206476844863667681754711702092645891212253401)
def q11EdgeS005G029082F00LogP6 : Rat := ((1726357368460209126948687040462052866259050277444230813974665690736734455900743214904109158850487624386107616557101043238348457023162001 : Rat) / 33895614918100890414801823411971681858873917834750638861867690639855974893989600199966498835765590218109057736969101309543237798698698385489990043281)
theorem q11EdgeS005G029082F00LogH6_exact : hsum (q11EdgeS005G029082F00LogY ^ 2) 6 0 = q11EdgeS005G029082F00LogH6 := by
  have hBridge1 : q11EdgeS005G029082F00LogY = N3.frac (186106221557) (2385129477109) := by simp only [q11EdgeS005G029082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2385129477109 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2385129477109 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5688842622574251754997881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (186106221557 : Int) * (186106221557 : Int) * (5688842622574251754997881 : Int) = (34635525702223171504249 : Int) * 2385129477109 * 2385129477109 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogY) = N3.frac (34635525702223171504249) (5688842622574251754997881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F00LogY ^ 2) = (q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogY) := pow_two q11EdgeS005G029082F00LogY
  have hBridge8 : (q11EdgeS005G029082F00LogY ^ 2) = N3.frac (34635525702223171504249) (5688842622574251754997881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G029082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G029082F00LogH5_exact : hsum (q11EdgeS005G029082F00LogY ^ 2) 5 1 = q11EdgeS005G029082F00LogH5 := by
  have hBridge1 : q11EdgeS005G029082F00LogY = N3.frac (186106221557) (2385129477109) := by simp only [q11EdgeS005G029082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2385129477109 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2385129477109 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5688842622574251754997881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (186106221557 : Int) * (186106221557 : Int) * (5688842622574251754997881 : Int) = (34635525702223171504249 : Int) * 2385129477109 * 2385129477109 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogY) = N3.frac (34635525702223171504249) (5688842622574251754997881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F00LogY ^ 2) = (q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogY) := pow_two q11EdgeS005G029082F00LogY
  have hBridge8 : (q11EdgeS005G029082F00LogY ^ 2) = N3.frac (34635525702223171504249) (5688842622574251754997881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5688842622574251754997881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34635525702223171504249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5688842622574251754997881 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082F00LogY ^ 2) * q11EdgeS005G029082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G029082F00LogY ^ 2) * q11EdgeS005G029082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G029082F00LogY ^ 2) * q11EdgeS005G029082F00LogH6)) = q11EdgeS005G029082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082F00LogY ^ 2) 5 0 q11EdgeS005G029082F00LogH6 q11EdgeS005G029082F00LogH5 q11EdgeS005G029082F00LogH6_exact hBridge32
theorem q11EdgeS005G029082F00LogH4_exact : hsum (q11EdgeS005G029082F00LogY ^ 2) 4 2 = q11EdgeS005G029082F00LogH4 := by
  have hBridge1 : q11EdgeS005G029082F00LogY = N3.frac (186106221557) (2385129477109) := by simp only [q11EdgeS005G029082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2385129477109 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2385129477109 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5688842622574251754997881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (186106221557 : Int) * (186106221557 : Int) * (5688842622574251754997881 : Int) = (34635525702223171504249 : Int) * 2385129477109 * 2385129477109 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogY) = N3.frac (34635525702223171504249) (5688842622574251754997881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F00LogY ^ 2) = (q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogY) := pow_two q11EdgeS005G029082F00LogY
  have hBridge8 : (q11EdgeS005G029082F00LogY ^ 2) = N3.frac (34635525702223171504249) (5688842622574251754997881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F00LogH4 = N3.frac (62888988579636777848514932) (563195419634850923744790219) := by simp only [q11EdgeS005G029082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5688842622574251754997881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (62577268848316769304976691 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34635525702223171504249 : Int) * (1 : Int) * (62577268848316769304976691 : Int) = (34635525702223171504249 : Int) * 5688842622574251754997881 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082F00LogY ^ 2) * q11EdgeS005G029082F00LogH5) = N3.frac (34635525702223171504249) (62577268848316769304976691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (62577268848316769304976691 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (563195419634850923744790219 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 62577268848316769304976691 + (34635525702223171504249 : Int) * 9) * (563195419634850923744790219 : Int) = (62888988579636777848514932 : Int) * 9 * 62577268848316769304976691 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G029082F00LogY ^ 2) * q11EdgeS005G029082F00LogH5)) = N3.frac (62888988579636777848514932) (563195419634850923744790219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (563195419634850923744790219 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (563195419634850923744790219 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (62888988579636777848514932 : Int) * 563195419634850923744790219 = (62888988579636777848514932 : Int) * 563195419634850923744790219 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G029082F00LogY ^ 2) * q11EdgeS005G029082F00LogH5)) = q11EdgeS005G029082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082F00LogY ^ 2) 4 1 q11EdgeS005G029082F00LogH5 q11EdgeS005G029082F00LogH4 q11EdgeS005G029082F00LogH5_exact hBridge32
theorem q11EdgeS005G029082F00LogH3_exact : hsum (q11EdgeS005G029082F00LogY ^ 2) 3 3 = q11EdgeS005G029082F00LogH3 := by
  have hBridge1 : q11EdgeS005G029082F00LogY = N3.frac (186106221557) (2385129477109) := by simp only [q11EdgeS005G029082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2385129477109 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2385129477109 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5688842622574251754997881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (186106221557 : Int) * (186106221557 : Int) * (5688842622574251754997881 : Int) = (34635525702223171504249 : Int) * 2385129477109 * 2385129477109 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogY) = N3.frac (34635525702223171504249) (5688842622574251754997881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F00LogY ^ 2) = (q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogY) := pow_two q11EdgeS005G029082F00LogY
  have hBridge8 : (q11EdgeS005G029082F00LogY ^ 2) = N3.frac (34635525702223171504249) (5688842622574251754997881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F00LogH3 = N3.frac (3219177460319689373609766671705739875742745380148415) (22427510756401320988232609475278674469821183941681573) := by simp only [q11EdgeS005G029082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082F00LogH4 = N3.frac (62888988579636777848514932) (563195419634850923744790219) := by simp only [q11EdgeS005G029082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5688842622574251754997881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (563195419634850923744790219 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3203930108057331569747515639325524924260169134525939 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34635525702223171504249 : Int) * (62888988579636777848514932 : Int) * (3203930108057331569747515639325524924260169134525939 : Int) = (2178193180336829123178718911459278783225177946068 : Int) * 5688842622574251754997881 * 563195419634850923744790219 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082F00LogY ^ 2) * q11EdgeS005G029082F00LogH4) = N3.frac (2178193180336829123178718911459278783225177946068) (3203930108057331569747515639325524924260169134525939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3203930108057331569747515639325524924260169134525939 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (22427510756401320988232609475278674469821183941681573 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3203930108057331569747515639325524924260169134525939 + (2178193180336829123178718911459278783225177946068 : Int) * 7) * (22427510756401320988232609475278674469821183941681573 : Int) = (3219177460319689373609766671705739875742745380148415 : Int) * 7 * 3203930108057331569747515639325524924260169134525939 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G029082F00LogY ^ 2) * q11EdgeS005G029082F00LogH4)) = N3.frac (3219177460319689373609766671705739875742745380148415) (22427510756401320988232609475278674469821183941681573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22427510756401320988232609475278674469821183941681573 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22427510756401320988232609475278674469821183941681573 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3219177460319689373609766671705739875742745380148415 : Int) * 22427510756401320988232609475278674469821183941681573 = (3219177460319689373609766671705739875742745380148415 : Int) * 22427510756401320988232609475278674469821183941681573 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G029082F00LogY ^ 2) * q11EdgeS005G029082F00LogH4)) = q11EdgeS005G029082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082F00LogY ^ 2) 3 2 q11EdgeS005G029082F00LogH4 q11EdgeS005G029082F00LogH3 q11EdgeS005G029082F00LogH4_exact hBridge32
theorem q11EdgeS005G029082F00LogH2_exact : hsum (q11EdgeS005G029082F00LogY ^ 2) 2 4 = q11EdgeS005G029082F00LogH2 := by
  have hBridge1 : q11EdgeS005G029082F00LogY = N3.frac (186106221557) (2385129477109) := by simp only [q11EdgeS005G029082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2385129477109 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2385129477109 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5688842622574251754997881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (186106221557 : Int) * (186106221557 : Int) * (5688842622574251754997881 : Int) = (34635525702223171504249 : Int) * 2385129477109 * 2385129477109 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogY) = N3.frac (34635525702223171504249) (5688842622574251754997881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F00LogY ^ 2) = (q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogY) := pow_two q11EdgeS005G029082F00LogY
  have hBridge8 : (q11EdgeS005G029082F00LogY ^ 2) = N3.frac (34635525702223171504249) (5688842622574251754997881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F00LogH2 = N3.frac (128144068627592932162621048273074614901008630055175134733589811093230307323488) (637932895546291657935290706998822372959081734774152443689456579288190958734065) := by simp only [q11EdgeS005G029082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082F00LogH3 = N3.frac (3219177460319689373609766671705739875742745380148415) (22427510756401320988232609475278674469821183941681573) := by simp only [q11EdgeS005G029082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5688842622574251754997881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (22427510756401320988232609475278674469821183941681573 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (127586579109258331587058141399764474591816346954830488737891315857638191746813 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34635525702223171504249 : Int) * (3219177460319689373609766671705739875742745380148415 : Int) * (127586579109258331587058141399764474591816346954830488737891315857638191746813 : Int) = (111497903666920115112581374662028061838456620068929199139699047118423115335 : Int) * 5688842622574251754997881 * 22427510756401320988232609475278674469821183941681573 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082F00LogY ^ 2) * q11EdgeS005G029082F00LogH3) = N3.frac (111497903666920115112581374662028061838456620068929199139699047118423115335) (127586579109258331587058141399764474591816346954830488737891315857638191746813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (127586579109258331587058141399764474591816346954830488737891315857638191746813 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (637932895546291657935290706998822372959081734774152443689456579288190958734065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 127586579109258331587058141399764474591816346954830488737891315857638191746813 + (111497903666920115112581374662028061838456620068929199139699047118423115335 : Int) * 5) * (637932895546291657935290706998822372959081734774152443689456579288190958734065 : Int) = (128144068627592932162621048273074614901008630055175134733589811093230307323488 : Int) * 5 * 127586579109258331587058141399764474591816346954830488737891315857638191746813 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G029082F00LogY ^ 2) * q11EdgeS005G029082F00LogH3)) = N3.frac (128144068627592932162621048273074614901008630055175134733589811093230307323488) (637932895546291657935290706998822372959081734774152443689456579288190958734065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (637932895546291657935290706998822372959081734774152443689456579288190958734065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (637932895546291657935290706998822372959081734774152443689456579288190958734065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (128144068627592932162621048273074614901008630055175134733589811093230307323488 : Int) * 637932895546291657935290706998822372959081734774152443689456579288190958734065 = (128144068627592932162621048273074614901008630055175134733589811093230307323488 : Int) * 637932895546291657935290706998822372959081734774152443689456579288190958734065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G029082F00LogY ^ 2) * q11EdgeS005G029082F00LogH3)) = q11EdgeS005G029082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082F00LogY ^ 2) 2 3 q11EdgeS005G029082F00LogH3 q11EdgeS005G029082F00LogH2 q11EdgeS005G029082F00LogH3_exact hBridge32
theorem q11EdgeS005G029082F00LogH1_exact : hsum (q11EdgeS005G029082F00LogY ^ 2) 1 5 = q11EdgeS005G029082F00LogH1 := by
  have hBridge1 : q11EdgeS005G029082F00LogY = N3.frac (186106221557) (2385129477109) := by simp only [q11EdgeS005G029082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2385129477109 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2385129477109 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5688842622574251754997881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (186106221557 : Int) * (186106221557 : Int) * (5688842622574251754997881 : Int) = (34635525702223171504249 : Int) * 2385129477109 * 2385129477109 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogY) = N3.frac (34635525702223171504249) (5688842622574251754997881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F00LogY ^ 2) = (q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogY) := pow_two q11EdgeS005G029082F00LogY
  have hBridge8 : (q11EdgeS005G029082F00LogY ^ 2) = N3.frac (34635525702223171504249) (5688842622574251754997881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F00LogH1 = N3.frac (1214138286024522459154089604245124428625302649351459732663452238845932484162102271958850464675515339267) (3629099846525952042543664180440952192002904084361784690360236795503205833945754485655087727892517516265) := by simp only [q11EdgeS005G029082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082F00LogH2 = N3.frac (128144068627592932162621048273074614901008630055175134733589811093230307323488) (637932895546291657935290706998822372959081734774152443689456579288190958734065) := by simp only [q11EdgeS005G029082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5688842622574251754997881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (637932895546291657935290706998822372959081734774152443689456579288190958734065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3629099846525952042543664180440952192002904084361784690360236795503205833945754485655087727892517516265 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34635525702223171504249 : Int) * (128144068627592932162621048273074614901008630055175134733589811093230307323488 : Int) * (3629099846525952042543664180440952192002904084361784690360236795503205833945754485655087727892517516265 : Int) = (4438337182538444972868210764807031291001287897531502543373307011530539513517443407154555378009500512 : Int) * 5688842622574251754997881 * 637932895546291657935290706998822372959081734774152443689456579288190958734065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082F00LogY ^ 2) * q11EdgeS005G029082F00LogH2) = N3.frac (4438337182538444972868210764807031291001287897531502543373307011530539513517443407154555378009500512) (3629099846525952042543664180440952192002904084361784690360236795503205833945754485655087727892517516265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3629099846525952042543664180440952192002904084361784690360236795503205833945754485655087727892517516265 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3629099846525952042543664180440952192002904084361784690360236795503205833945754485655087727892517516265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3629099846525952042543664180440952192002904084361784690360236795503205833945754485655087727892517516265 + (4438337182538444972868210764807031291001287897531502543373307011530539513517443407154555378009500512 : Int) * 3) * (3629099846525952042543664180440952192002904084361784690360236795503205833945754485655087727892517516265 : Int) = (1214138286024522459154089604245124428625302649351459732663452238845932484162102271958850464675515339267 : Int) * 3 * 3629099846525952042543664180440952192002904084361784690360236795503205833945754485655087727892517516265 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G029082F00LogY ^ 2) * q11EdgeS005G029082F00LogH2)) = N3.frac (1214138286024522459154089604245124428625302649351459732663452238845932484162102271958850464675515339267) (3629099846525952042543664180440952192002904084361784690360236795503205833945754485655087727892517516265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3629099846525952042543664180440952192002904084361784690360236795503205833945754485655087727892517516265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3629099846525952042543664180440952192002904084361784690360236795503205833945754485655087727892517516265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1214138286024522459154089604245124428625302649351459732663452238845932484162102271958850464675515339267 : Int) * 3629099846525952042543664180440952192002904084361784690360236795503205833945754485655087727892517516265 = (1214138286024522459154089604245124428625302649351459732663452238845932484162102271958850464675515339267 : Int) * 3629099846525952042543664180440952192002904084361784690360236795503205833945754485655087727892517516265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G029082F00LogY ^ 2) * q11EdgeS005G029082F00LogH2)) = q11EdgeS005G029082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082F00LogY ^ 2) 1 4 q11EdgeS005G029082F00LogH2 q11EdgeS005G029082F00LogH1 q11EdgeS005G029082F00LogH2_exact hBridge32
theorem q11EdgeS005G029082F00LogH0_exact : hsum (q11EdgeS005G029082F00LogY ^ 2) 0 6 = q11EdgeS005G029082F00LogH0 := by
  have hBridge1 : q11EdgeS005G029082F00LogY = N3.frac (186106221557) (2385129477109) := by simp only [q11EdgeS005G029082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2385129477109 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2385129477109 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5688842622574251754997881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (186106221557 : Int) * (186106221557 : Int) * (5688842622574251754997881 : Int) = (34635525702223171504249 : Int) * 2385129477109 * 2385129477109 := by decide +kernel
  have hBridge6 : (q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogY) = N3.frac (34635525702223171504249) (5688842622574251754997881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F00LogY ^ 2) = (q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogY) := pow_two q11EdgeS005G029082F00LogY
  have hBridge8 : (q11EdgeS005G029082F00LogY ^ 2) = N3.frac (34635525702223171504249) (5688842622574251754997881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G029082F00LogH0 = N3.frac (20687430206306167100784388747606487229794051000579616334984278075075490417472843085201296361496551971849355666754390540425079948) (20645377888494511564680422636648932911501151748625614672354956375888070226064081270442267452608517280076047751018013050458034465) := by simp only [q11EdgeS005G029082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G029082F00LogH1 = N3.frac (1214138286024522459154089604245124428625302649351459732663452238845932484162102271958850464675515339267) (3629099846525952042543664180440952192002904084361784690360236795503205833945754485655087727892517516265) := by simp only [q11EdgeS005G029082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5688842622574251754997881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3629099846525952042543664180440952192002904084361784690360236795503205833945754485655087727892517516265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (20645377888494511564680422636648932911501151748625614672354956375888070226064081270442267452608517280076047751018013050458034465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34635525702223171504249 : Int) * (1214138286024522459154089604245124428625302649351459732663452238845932484162102271958850464675515339267 : Int) * (20645377888494511564680422636648932911501151748625614672354956375888070226064081270442267452608517280076047751018013050458034465 : Int) = (42052317811655536103966110957554318292899251954001662629321699187420191408761814759028908888034691773307915736377489967045483 : Int) * 5688842622574251754997881 * 3629099846525952042543664180440952192002904084361784690360236795503205833945754485655087727892517516265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G029082F00LogY ^ 2) * q11EdgeS005G029082F00LogH1) = N3.frac (42052317811655536103966110957554318292899251954001662629321699187420191408761814759028908888034691773307915736377489967045483) (20645377888494511564680422636648932911501151748625614672354956375888070226064081270442267452608517280076047751018013050458034465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (20645377888494511564680422636648932911501151748625614672354956375888070226064081270442267452608517280076047751018013050458034465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (20645377888494511564680422636648932911501151748625614672354956375888070226064081270442267452608517280076047751018013050458034465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 20645377888494511564680422636648932911501151748625614672354956375888070226064081270442267452608517280076047751018013050458034465 + (42052317811655536103966110957554318292899251954001662629321699187420191408761814759028908888034691773307915736377489967045483 : Int) * 1) * (20645377888494511564680422636648932911501151748625614672354956375888070226064081270442267452608517280076047751018013050458034465 : Int) = (20687430206306167100784388747606487229794051000579616334984278075075490417472843085201296361496551971849355666754390540425079948 : Int) * 1 * 20645377888494511564680422636648932911501151748625614672354956375888070226064081270442267452608517280076047751018013050458034465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G029082F00LogY ^ 2) * q11EdgeS005G029082F00LogH1)) = N3.frac (20687430206306167100784388747606487229794051000579616334984278075075490417472843085201296361496551971849355666754390540425079948) (20645377888494511564680422636648932911501151748625614672354956375888070226064081270442267452608517280076047751018013050458034465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20645377888494511564680422636648932911501151748625614672354956375888070226064081270442267452608517280076047751018013050458034465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (20645377888494511564680422636648932911501151748625614672354956375888070226064081270442267452608517280076047751018013050458034465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (20687430206306167100784388747606487229794051000579616334984278075075490417472843085201296361496551971849355666754390540425079948 : Int) * 20645377888494511564680422636648932911501151748625614672354956375888070226064081270442267452608517280076047751018013050458034465 = (20687430206306167100784388747606487229794051000579616334984278075075490417472843085201296361496551971849355666754390540425079948 : Int) * 20645377888494511564680422636648932911501151748625614672354956375888070226064081270442267452608517280076047751018013050458034465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G029082F00LogY ^ 2) * q11EdgeS005G029082F00LogH1)) = q11EdgeS005G029082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G029082F00LogY ^ 2) 0 5 q11EdgeS005G029082F00LogH1 q11EdgeS005G029082F00LogH0 q11EdgeS005G029082F00LogH1_exact hBridge32
theorem q11EdgeS005G029082F00LogP0_exact : (q11EdgeS005G029082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G029082F00LogP0 := by
  have hBridge1 : q11EdgeS005G029082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G029082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G029082F00LogP1_exact : (q11EdgeS005G029082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G029082F00LogP1 := by
  have hBridge1 : q11EdgeS005G029082F00LogP1 = N3.frac (34635525702223171504249) (5688842622574251754997881) := by simp only [q11EdgeS005G029082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082F00LogY = N3.frac (186106221557) (2385129477109) := by simp only [q11EdgeS005G029082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2385129477109 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2385129477109 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5688842622574251754997881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (186106221557 : Int) * (186106221557 : Int) * (5688842622574251754997881 : Int) = (34635525702223171504249 : Int) * 2385129477109 * 2385129477109 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogY) = N3.frac (34635525702223171504249) (5688842622574251754997881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F00LogY ^ 2) = (q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogY) := pow_two q11EdgeS005G029082F00LogY
  have hBridge10 : (q11EdgeS005G029082F00LogY ^ 2) = N3.frac (34635525702223171504249) (5688842622574251754997881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5688842622574251754997881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5688842622574251754997881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (34635525702223171504249 : Int) * (5688842622574251754997881 : Int) = (34635525702223171504249 : Int) * 1 * 5688842622574251754997881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082F00LogP0 * (q11EdgeS005G029082F00LogY ^ 2)) = N3.frac (34635525702223171504249) (5688842622574251754997881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5688842622574251754997881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5688842622574251754997881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34635525702223171504249 : Int) * 5688842622574251754997881 = (34635525702223171504249 : Int) * 5688842622574251754997881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082F00LogP0 * (q11EdgeS005G029082F00LogY ^ 2)) = q11EdgeS005G029082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F00LogY ^ 2) 0 q11EdgeS005G029082F00LogP0 q11EdgeS005G029082F00LogP1 q11EdgeS005G029082F00LogP0_exact hBridge19
theorem q11EdgeS005G029082F00LogP2_exact : (q11EdgeS005G029082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G029082F00LogP2 := by
  have hBridge1 : q11EdgeS005G029082F00LogP2 = N3.frac (1199619640669361917546790288935904761425054001) (32362930384417490603510258983086110346062314490161) := by simp only [q11EdgeS005G029082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082F00LogP1 = N3.frac (34635525702223171504249) (5688842622574251754997881) := by simp only [q11EdgeS005G029082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082F00LogY = N3.frac (186106221557) (2385129477109) := by simp only [q11EdgeS005G029082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2385129477109 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2385129477109 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5688842622574251754997881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (186106221557 : Int) * (186106221557 : Int) * (5688842622574251754997881 : Int) = (34635525702223171504249 : Int) * 2385129477109 * 2385129477109 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogY) = N3.frac (34635525702223171504249) (5688842622574251754997881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F00LogY ^ 2) = (q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogY) := pow_two q11EdgeS005G029082F00LogY
  have hBridge10 : (q11EdgeS005G029082F00LogY ^ 2) = N3.frac (34635525702223171504249) (5688842622574251754997881) := hBridge9.trans hBridge8
  have hInt11 : (5688842622574251754997881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5688842622574251754997881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32362930384417490603510258983086110346062314490161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (34635525702223171504249 : Int) * (34635525702223171504249 : Int) * (32362930384417490603510258983086110346062314490161 : Int) = (1199619640669361917546790288935904761425054001 : Int) * 5688842622574251754997881 * 5688842622574251754997881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082F00LogP1 * (q11EdgeS005G029082F00LogY ^ 2)) = N3.frac (1199619640669361917546790288935904761425054001) (32362930384417490603510258983086110346062314490161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32362930384417490603510258983086110346062314490161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (32362930384417490603510258983086110346062314490161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1199619640669361917546790288935904761425054001 : Int) * 32362930384417490603510258983086110346062314490161 = (1199619640669361917546790288935904761425054001 : Int) * 32362930384417490603510258983086110346062314490161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082F00LogP1 * (q11EdgeS005G029082F00LogY ^ 2)) = q11EdgeS005G029082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F00LogY ^ 2) 1 q11EdgeS005G029082F00LogP1 q11EdgeS005G029082F00LogP2 q11EdgeS005G029082F00LogP1_exact hBridge19
theorem q11EdgeS005G029082F00LogP3_exact : (q11EdgeS005G029082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G029082F00LogP3 := by
  have hBridge1 : q11EdgeS005G029082F00LogP3 = N3.frac (41549456897295410098866686196429447891585207205526464472279225950249) (184107617762277534757659655699515836351827340483160878409655578438150348841) := by simp only [q11EdgeS005G029082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082F00LogP2 = N3.frac (1199619640669361917546790288935904761425054001) (32362930384417490603510258983086110346062314490161) := by simp only [q11EdgeS005G029082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082F00LogY = N3.frac (186106221557) (2385129477109) := by simp only [q11EdgeS005G029082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2385129477109 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2385129477109 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5688842622574251754997881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (186106221557 : Int) * (186106221557 : Int) * (5688842622574251754997881 : Int) = (34635525702223171504249 : Int) * 2385129477109 * 2385129477109 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogY) = N3.frac (34635525702223171504249) (5688842622574251754997881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F00LogY ^ 2) = (q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogY) := pow_two q11EdgeS005G029082F00LogY
  have hBridge10 : (q11EdgeS005G029082F00LogY ^ 2) = N3.frac (34635525702223171504249) (5688842622574251754997881) := hBridge9.trans hBridge8
  have hInt11 : (32362930384417490603510258983086110346062314490161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5688842622574251754997881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (184107617762277534757659655699515836351827340483160878409655578438150348841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1199619640669361917546790288935904761425054001 : Int) * (34635525702223171504249 : Int) * (184107617762277534757659655699515836351827340483160878409655578438150348841 : Int) = (41549456897295410098866686196429447891585207205526464472279225950249 : Int) * 32362930384417490603510258983086110346062314490161 * 5688842622574251754997881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082F00LogP2 * (q11EdgeS005G029082F00LogY ^ 2)) = N3.frac (41549456897295410098866686196429447891585207205526464472279225950249) (184107617762277534757659655699515836351827340483160878409655578438150348841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (184107617762277534757659655699515836351827340483160878409655578438150348841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (184107617762277534757659655699515836351827340483160878409655578438150348841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (41549456897295410098866686196429447891585207205526464472279225950249 : Int) * 184107617762277534757659655699515836351827340483160878409655578438150348841 = (41549456897295410098866686196429447891585207205526464472279225950249 : Int) * 184107617762277534757659655699515836351827340483160878409655578438150348841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082F00LogP2 * (q11EdgeS005G029082F00LogY ^ 2)) = q11EdgeS005G029082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F00LogY ^ 2) 2 q11EdgeS005G029082F00LogP2 q11EdgeS005G029082F00LogP3 q11EdgeS005G029082F00LogP2_exact hBridge19
theorem q11EdgeS005G029082F00LogP4_exact : (q11EdgeS005G029082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G029082F00LogP4 := by
  have hBridge1 : q11EdgeS005G029082F00LogP4 = N3.frac (1439087282279689005562425875799488187247240157868773088832030691702771823616668425766108001) (1047359263066652826130927613402872205484243602990414052052016391198616402293147037707096025365805921) := by simp only [q11EdgeS005G029082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082F00LogP3 = N3.frac (41549456897295410098866686196429447891585207205526464472279225950249) (184107617762277534757659655699515836351827340483160878409655578438150348841) := by simp only [q11EdgeS005G029082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082F00LogY = N3.frac (186106221557) (2385129477109) := by simp only [q11EdgeS005G029082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2385129477109 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2385129477109 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5688842622574251754997881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (186106221557 : Int) * (186106221557 : Int) * (5688842622574251754997881 : Int) = (34635525702223171504249 : Int) * 2385129477109 * 2385129477109 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogY) = N3.frac (34635525702223171504249) (5688842622574251754997881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F00LogY ^ 2) = (q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogY) := pow_two q11EdgeS005G029082F00LogY
  have hBridge10 : (q11EdgeS005G029082F00LogY ^ 2) = N3.frac (34635525702223171504249) (5688842622574251754997881) := hBridge9.trans hBridge8
  have hInt11 : (184107617762277534757659655699515836351827340483160878409655578438150348841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5688842622574251754997881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1047359263066652826130927613402872205484243602990414052052016391198616402293147037707096025365805921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (41549456897295410098866686196429447891585207205526464472279225950249 : Int) * (34635525702223171504249 : Int) * (1047359263066652826130927613402872205484243602990414052052016391198616402293147037707096025365805921 : Int) = (1439087282279689005562425875799488187247240157868773088832030691702771823616668425766108001 : Int) * 184107617762277534757659655699515836351827340483160878409655578438150348841 * 5688842622574251754997881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082F00LogP3 * (q11EdgeS005G029082F00LogY ^ 2)) = N3.frac (1439087282279689005562425875799488187247240157868773088832030691702771823616668425766108001) (1047359263066652826130927613402872205484243602990414052052016391198616402293147037707096025365805921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1047359263066652826130927613402872205484243602990414052052016391198616402293147037707096025365805921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1047359263066652826130927613402872205484243602990414052052016391198616402293147037707096025365805921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1439087282279689005562425875799488187247240157868773088832030691702771823616668425766108001 : Int) * 1047359263066652826130927613402872205484243602990414052052016391198616402293147037707096025365805921 = (1439087282279689005562425875799488187247240157868773088832030691702771823616668425766108001 : Int) * 1047359263066652826130927613402872205484243602990414052052016391198616402293147037707096025365805921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082F00LogP3 * (q11EdgeS005G029082F00LogY ^ 2)) = q11EdgeS005G029082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F00LogY ^ 2) 3 q11EdgeS005G029082F00LogP3 q11EdgeS005G029082F00LogP4 q11EdgeS005G029082F00LogP3_exact hBridge19
theorem q11EdgeS005G029082F00LogP5_exact : (q11EdgeS005G029082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G029082F00LogP5 := by
  have hBridge1 : q11EdgeS005G029082F00LogP5 = N3.frac (49843544553140660978256185864034306418822908140682700625953062507502886033477173407313257505271426814825364396249) (5958262016881532919099689072625954664213896608549960944402584812666109733351827206476844863667681754711702092645891212253401) := by simp only [q11EdgeS005G029082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082F00LogP4 = N3.frac (1439087282279689005562425875799488187247240157868773088832030691702771823616668425766108001) (1047359263066652826130927613402872205484243602990414052052016391198616402293147037707096025365805921) := by simp only [q11EdgeS005G029082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082F00LogY = N3.frac (186106221557) (2385129477109) := by simp only [q11EdgeS005G029082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2385129477109 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2385129477109 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5688842622574251754997881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (186106221557 : Int) * (186106221557 : Int) * (5688842622574251754997881 : Int) = (34635525702223171504249 : Int) * 2385129477109 * 2385129477109 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogY) = N3.frac (34635525702223171504249) (5688842622574251754997881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F00LogY ^ 2) = (q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogY) := pow_two q11EdgeS005G029082F00LogY
  have hBridge10 : (q11EdgeS005G029082F00LogY ^ 2) = N3.frac (34635525702223171504249) (5688842622574251754997881) := hBridge9.trans hBridge8
  have hInt11 : (1047359263066652826130927613402872205484243602990414052052016391198616402293147037707096025365805921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5688842622574251754997881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5958262016881532919099689072625954664213896608549960944402584812666109733351827206476844863667681754711702092645891212253401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1439087282279689005562425875799488187247240157868773088832030691702771823616668425766108001 : Int) * (34635525702223171504249 : Int) * (5958262016881532919099689072625954664213896608549960944402584812666109733351827206476844863667681754711702092645891212253401 : Int) = (49843544553140660978256185864034306418822908140682700625953062507502886033477173407313257505271426814825364396249 : Int) * 1047359263066652826130927613402872205484243602990414052052016391198616402293147037707096025365805921 * 5688842622574251754997881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082F00LogP4 * (q11EdgeS005G029082F00LogY ^ 2)) = N3.frac (49843544553140660978256185864034306418822908140682700625953062507502886033477173407313257505271426814825364396249) (5958262016881532919099689072625954664213896608549960944402584812666109733351827206476844863667681754711702092645891212253401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5958262016881532919099689072625954664213896608549960944402584812666109733351827206476844863667681754711702092645891212253401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5958262016881532919099689072625954664213896608549960944402584812666109733351827206476844863667681754711702092645891212253401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (49843544553140660978256185864034306418822908140682700625953062507502886033477173407313257505271426814825364396249 : Int) * 5958262016881532919099689072625954664213896608549960944402584812666109733351827206476844863667681754711702092645891212253401 = (49843544553140660978256185864034306418822908140682700625953062507502886033477173407313257505271426814825364396249 : Int) * 5958262016881532919099689072625954664213896608549960944402584812666109733351827206476844863667681754711702092645891212253401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082F00LogP4 * (q11EdgeS005G029082F00LogY ^ 2)) = q11EdgeS005G029082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F00LogY ^ 2) 4 q11EdgeS005G029082F00LogP4 q11EdgeS005G029082F00LogP5 q11EdgeS005G029082F00LogP4_exact hBridge19
theorem q11EdgeS005G029082F00LogP6_exact : (q11EdgeS005G029082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G029082F00LogP6 := by
  have hBridge1 : q11EdgeS005G029082F00LogP6 = N3.frac (1726357368460209126948687040462052866259050277444230813974665690736734455900743214904109158850487624386107616557101043238348457023162001) (33895614918100890414801823411971681858873917834750638861867690639855974893989600199966498835765590218109057736969101309543237798698698385489990043281) := by simp only [q11EdgeS005G029082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G029082F00LogP5 = N3.frac (49843544553140660978256185864034306418822908140682700625953062507502886033477173407313257505271426814825364396249) (5958262016881532919099689072625954664213896608549960944402584812666109733351827206476844863667681754711702092645891212253401) := by simp only [q11EdgeS005G029082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082F00LogY = N3.frac (186106221557) (2385129477109) := by simp only [q11EdgeS005G029082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2385129477109 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2385129477109 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5688842622574251754997881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (186106221557 : Int) * (186106221557 : Int) * (5688842622574251754997881 : Int) = (34635525702223171504249 : Int) * 2385129477109 * 2385129477109 := by decide +kernel
  have hBridge8 : (q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogY) = N3.frac (34635525702223171504249) (5688842622574251754997881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F00LogY ^ 2) = (q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogY) := pow_two q11EdgeS005G029082F00LogY
  have hBridge10 : (q11EdgeS005G029082F00LogY ^ 2) = N3.frac (34635525702223171504249) (5688842622574251754997881) := hBridge9.trans hBridge8
  have hInt11 : (5958262016881532919099689072625954664213896608549960944402584812666109733351827206476844863667681754711702092645891212253401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5688842622574251754997881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (33895614918100890414801823411971681858873917834750638861867690639855974893989600199966498835765590218109057736969101309543237798698698385489990043281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (49843544553140660978256185864034306418822908140682700625953062507502886033477173407313257505271426814825364396249 : Int) * (34635525702223171504249 : Int) * (33895614918100890414801823411971681858873917834750638861867690639855974893989600199966498835765590218109057736969101309543237798698698385489990043281 : Int) = (1726357368460209126948687040462052866259050277444230813974665690736734455900743214904109158850487624386107616557101043238348457023162001 : Int) * 5958262016881532919099689072625954664213896608549960944402584812666109733351827206476844863667681754711702092645891212253401 * 5688842622574251754997881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G029082F00LogP5 * (q11EdgeS005G029082F00LogY ^ 2)) = N3.frac (1726357368460209126948687040462052866259050277444230813974665690736734455900743214904109158850487624386107616557101043238348457023162001) (33895614918100890414801823411971681858873917834750638861867690639855974893989600199966498835765590218109057736969101309543237798698698385489990043281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33895614918100890414801823411971681858873917834750638861867690639855974893989600199966498835765590218109057736969101309543237798698698385489990043281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (33895614918100890414801823411971681858873917834750638861867690639855974893989600199966498835765590218109057736969101309543237798698698385489990043281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1726357368460209126948687040462052866259050277444230813974665690736734455900743214904109158850487624386107616557101043238348457023162001 : Int) * 33895614918100890414801823411971681858873917834750638861867690639855974893989600199966498835765590218109057736969101309543237798698698385489990043281 = (1726357368460209126948687040462052866259050277444230813974665690736734455900743214904109158850487624386107616557101043238348457023162001 : Int) * 33895614918100890414801823411971681858873917834750638861867690639855974893989600199966498835765590218109057736969101309543237798698698385489990043281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G029082F00LogP5 * (q11EdgeS005G029082F00LogY ^ 2)) = q11EdgeS005G029082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F00LogY ^ 2) 5 q11EdgeS005G029082F00LogP5 q11EdgeS005G029082F00LogP6 q11EdgeS005G029082F00LogP5_exact hBridge19
def q11EdgeS005G029082F00LogPositive : QI := ⟨((-73773638619 : Rat) / 137438953472), ((-295094554475 : Rat) / 549755813888)⟩
theorem q11EdgeS005G029082F00LogPositive_exact : logPos q11EdgeS005G029082F00LogArgument q11EdgeS005G029082F00LogK = q11EdgeS005G029082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G029082F00LogArgument q11EdgeS005G029082F00LogK q11EdgeS005G029082F00LogDown q11EdgeS005G029082F00LogUp q11EdgeS005G029082F00LogY q11EdgeS005G029082F00LogH0 q11EdgeS005G029082F00LogP6 q11EdgeS005G029082F00LogPositive
    q11EdgeS005G029082F00LogDown_exact q11EdgeS005G029082F00LogUp_exact q11EdgeS005G029082F00LogY_exact q11EdgeS005G029082F00LogH0_exact q11EdgeS005G029082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082F00LogDown = N3.frac (1285617849333) (1099511627776) := by simp only [q11EdgeS005G029082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G029082F00LogUp = N3.frac (642808924667) (549755813888) := by simp only [q11EdgeS005G029082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G029082F00LogY = N3.frac (186106221557) (2385129477109) := by simp only [q11EdgeS005G029082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G029082F00LogH0 = N3.frac (20687430206306167100784388747606487229794051000579616334984278075075490417472843085201296361496551971849355666754390540425079948) (20645377888494511564680422636648932911501151748625614672354956375888070226064081270442267452608517280076047751018013050458034465) := by simp only [q11EdgeS005G029082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G029082F00LogP6 = N3.frac (1726357368460209126948687040462052866259050277444230813974665690736734455900743214904109158850487624386107616557101043238348457023162001) (33895614918100890414801823411971681858873917834750638861867690639855974893989600199966498835765590218109057736969101309543237798698698385489990043281) := by simp only [q11EdgeS005G029082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1285617849333 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G029082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2385129477109 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2385129477109 ≤ (186106221557 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G029082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2385129477109 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (20645377888494511564680422636648932911501151748625614672354956375888070226064081270442267452608517280076047751018013050458034465 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (49241899367902624875482569876039596455211563042450673332877695458466418593803293583696445786412482258307574676140908889479109776453350561685 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (186106221557 : Int) * (20687430206306167100784388747606487229794051000579616334984278075075490417472843085201296361496551971849355666754390540425079948 : Int) * (49241899367902624875482569876039596455211563042450673332877695458466418593803293583696445786412482258307574676140908889479109776453350561685 : Int) = (3850059469419789753034043800748870665838542826994427613056640385551696699134631359245167888596295265364561412744686065018854893761926039036 : Int) * 2385129477109 * 20645377888494511564680422636648932911501151748625614672354956375888070226064081270442267452608517280076047751018013050458034465 := by decide +kernel
  have hBridge21 : (q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogH0) = N3.frac (3850059469419789753034043800748870665838542826994427613056640385551696699134631359245167888596295265364561412744686065018854893761926039036) (49241899367902624875482569876039596455211563042450673332877695458466418593803293583696445786412482258307574676140908889479109776453350561685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (49241899367902624875482569876039596455211563042450673332877695458466418593803293583696445786412482258307574676140908889479109776453350561685 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (49241899367902624875482569876039596455211563042450673332877695458466418593803293583696445786412482258307574676140908889479109776453350561685 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (3850059469419789753034043800748870665838542826994427613056640385551696699134631359245167888596295265364561412744686065018854893761926039036 : Int) * (49241899367902624875482569876039596455211563042450673332877695458466418593803293583696445786412482258307574676140908889479109776453350561685 : Int) = (7700118938839579506068087601497741331677085653988855226113280771103393398269262718490335777192590530729122825489372130037709787523852078072 : Int) * 1 * 49241899367902624875482569876039596455211563042450673332877695458466418593803293583696445786412482258307574676140908889479109776453350561685 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogH0)) = N3.frac (7700118938839579506068087601497741331677085653988855226113280771103393398269262718490335777192590530729122825489372130037709787523852078072) (49241899367902624875482569876039596455211563042450673332877695458466418593803293583696445786412482258307574676140908889479109776453350561685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2385129477109 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (33895614918100890414801823411971681858873917834750638861867690639855974893989600199966498835765590218109057736969101309543237798698698385489990043281 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (80845430285897996614363583188455771842771248776757020738010179854981055033970846831830057207467039464613222142913803464920509922437070680822642464684427808754629 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (186106221557 : Int) * (1726357368460209126948687040462052866259050277444230813974665690736734455900743214904109158850487624386107616557101043238348457023162001 : Int) * (80845430285897996614363583188455771842771248776757020738010179854981055033970846831830057207467039464613222142913803464920509922437070680822642464684427808754629 : Int) = (321285846901215163718465889722485434379053700690438339577015584825257145208539562753908603626741757261487540199821048294551914701521680038809455557 : Int) * 2385129477109 * 33895614918100890414801823411971681858873917834750638861867690639855974893989600199966498835765590218109057736969101309543237798698698385489990043281 := by decide +kernel
  have hBridge31 : (q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogP6) = N3.frac (321285846901215163718465889722485434379053700690438339577015584825257145208539562753908603626741757261487540199821048294551914701521680038809455557) (80845430285897996614363583188455771842771248776757020738010179854981055033970846831830057207467039464613222142913803464920509922437070680822642464684427808754629) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2385129477109 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2385129477109 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5688842622574251754997881 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (186106221557 : Int) * (186106221557 : Int) * (5688842622574251754997881 : Int) = (34635525702223171504249 : Int) * 2385129477109 * 2385129477109 := by decide +kernel
  have hBridge36 : (q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogY) = N3.frac (34635525702223171504249) (5688842622574251754997881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G029082F00LogY ^ 2) = (q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogY) := pow_two q11EdgeS005G029082F00LogY
  have hBridge38 : (q11EdgeS005G029082F00LogY ^ 2) = N3.frac (34635525702223171504249) (5688842622574251754997881) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5688842622574251754997881 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5688842622574251754997881 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5688842622574251754997881 - (34635525702223171504249 : Int) * 1) * (5688842622574251754997881 : Int) = (5654207096872028583493632 : Int) * 1 * 5688842622574251754997881 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G029082F00LogY ^ 2)) = N3.frac (5654207096872028583493632) (5688842622574251754997881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (80845430285897996614363583188455771842771248776757020738010179854981055033970846831830057207467039464613222142913803464920509922437070680822642464684427808754629 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5688842622574251754997881 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (80353216989741206338328358423764228579154162429337687374094504924393660072841562231775049784511650362904945214444095152645595276058548139177006259693692636889088 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5654207096872028583493632 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (321285846901215163718465889722485434379053700690438339577015584825257145208539562753908603626741757261487540199821048294551914701521680038809455557 : Int) * 5688842622574251754997881 * (80353216989741206338328358423764228579154162429337687374094504924393660072841562231775049784511650362904945214444095152645595276058548139177006259693692636889088 : Int) = (321285846901215163718465889722485434379053700690438339577015584825257145208539562753908603626741757261487540199821048294551914701521680038809455557 : Int) * 80845430285897996614363583188455771842771248776757020738010179854981055033970846831830057207467039464613222142913803464920509922437070680822642464684427808754629 * (5654207096872028583493632 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogP6) / ((1 : Rat) - (q11EdgeS005G029082F00LogY ^ 2))) = N3.frac (321285846901215163718465889722485434379053700690438339577015584825257145208539562753908603626741757261487540199821048294551914701521680038809455557) (80353216989741206338328358423764228579154162429337687374094504924393660072841562231775049784511650362904945214444095152645595276058548139177006259693692636889088) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (80353216989741206338328358423764228579154162429337687374094504924393660072841562231775049784511650362904945214444095152645595276058548139177006259693692636889088 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (40176608494870603169164179211882114289577081214668843687047252462196830036420781115887524892255825181452472607222047576322797638029274069588503129846846318444544 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (321285846901215163718465889722485434379053700690438339577015584825257145208539562753908603626741757261487540199821048294551914701521680038809455557 : Int) * (40176608494870603169164179211882114289577081214668843687047252462196830036420781115887524892255825181452472607222047576322797638029274069588503129846846318444544 : Int) = (321285846901215163718465889722485434379053700690438339577015584825257145208539562753908603626741757261487540199821048294551914701521680038809455557 : Int) * 1 * 80353216989741206338328358423764228579154162429337687374094504924393660072841562231775049784511650362904945214444095152645595276058548139177006259693692636889088 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogP6) / ((1 : Rat) - (q11EdgeS005G029082F00LogY ^ 2)))) = N3.frac (321285846901215163718465889722485434379053700690438339577015584825257145208539562753908603626741757261487540199821048294551914701521680038809455557) (40176608494870603169164179211882114289577081214668843687047252462196830036420781115887524892255825181452472607222047576322797638029274069588503129846846318444544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge60 : (q11EdgeS005G029082F00LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G029082F00LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge61 : (q11EdgeS005G029082F00LogK : Rat) = N3.frac (-1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G029082F00LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((642808924667 : Int) * 1099511627776 - (1285617849333 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G029082F00LogUp - q11EdgeS005G029082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1285617849333 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1285617849333 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1285617849333 : Int) = (1 : Int) * 1099511627776 * (1285617849333 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G029082F00LogUp - q11EdgeS005G029082F00LogDown) / q11EdgeS005G029082F00LogDown) = N3.frac (1) (1285617849333) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (49241899367902624875482569876039596455211563042450673332877695458466418593803293583696445786412482258307574676140908889479109776453350561685 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (40176608494870603169164179211882114289577081214668843687047252462196830036420781115887524892255825181452472607222047576322797638029274069588503129846846318444544 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (46403982811575546660384626989723842004461528802942514458539576593837338692066002188850091250555478084577605861341464950652831271923811550374721114973107497803448320 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((7700118938839579506068087601497741331677085653988855226113280771103393398269262718490335777192590530729122825489372130037709787523852078072 : Int) * 40176608494870603169164179211882114289577081214668843687047252462196830036420781115887524892255825181452472607222047576322797638029274069588503129846846318444544 - (321285846901215163718465889722485434379053700690438339577015584825257145208539562753908603626741757261487540199821048294551914701521680038809455557 : Int) * 49241899367902624875482569876039596455211563042450673332877695458466418593803293583696445786412482258307574676140908889479109776453350561685) * (46403982811575546660384626989723842004461528802942514458539576593837338692066002188850091250555478084577605861341464950652831271923811550374721114973107497803448320 : Int) = (7256344525123872958152682974577205656719772788564795691286094127381570899242328475790936981748240642013526480389637207466600081174963498365766236307839455241971249 : Int) * 49241899367902624875482569876039596455211563042450673332877695458466418593803293583696445786412482258307574676140908889479109776453350561685 * 40176608494870603169164179211882114289577081214668843687047252462196830036420781115887524892255825181452472607222047576322797638029274069588503129846846318444544 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogP6) / ((1 : Rat) - (q11EdgeS005G029082F00LogY ^ 2))))) = N3.frac (7256344525123872958152682974577205656719772788564795691286094127381570899242328475790936981748240642013526480389637207466600081174963498365766236307839455241971249) (46403982811575546660384626989723842004461528802942514458539576593837338692066002188850091250555478084577605861341464950652831271923811550374721114973107497803448320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G029082F00LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (46403982811575546660384626989723842004461528802942514458539576593837338692066002188850091250555478084577605861341464950652831271923811550374721114973107497803448320 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (4425428658635668436087095927212127876707222824377299733976323756583913678366279810795792698913142975290070139059206481042178275291806368863556014535246610432000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((7256344525123872958152682974577205656719772788564795691286094127381570899242328475790936981748240642013526480389637207466600081174963498365766236307839455241971249 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 46403982811575546660384626989723842004461528802942514458539576593837338692066002188850091250555478084577605861341464950652831271923811550374721114973107497803448320) * (4425428658635668436087095927212127876707222824377299733976323756583913678366279810795792698913142975290070139059206481042178275291806368863556014535246610432000000000000000000000 : Int) = (-2375454457041919811258941841653187840470286744808534621219711848677126669130617946736802313674058155133539605521621296692823988945154319790174942256805543066637018097902796257951 : Int) * 46403982811575546660384626989723842004461528802942514458539576593837338692066002188850091250555478084577605861341464950652831271923811550374721114973107497803448320 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogP6) / ((1 : Rat) - (q11EdgeS005G029082F00LogY ^ 2))))) + ((q11EdgeS005G029082F00LogK : Rat) * L2.hi)) = N3.frac (-2375454457041919811258941841653187840470286744808534621219711848677126669130617946736802313674058155133539605521621296692823988945154319790174942256805543066637018097902796257951) (4425428658635668436087095927212127876707222824377299733976323756583913678366279810795792698913142975290070139059206481042178275291806368863556014535246610432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (49241899367902624875482569876039596455211563042450673332877695458466418593803293583696445786412482258307574676140908889479109776453350561685 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (40176608494870603169164179211882114289577081214668843687047252462196830036420781115887524892255825181452472607222047576322797638029274069588503129846846318444544 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (46403982811575546660384626989723842004461528802942514458539576593837338692066002188850091250555478084577605861341464950652831271923811550374721114973107497803448320 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((7700118938839579506068087601497741331677085653988855226113280771103393398269262718490335777192590530729122825489372130037709787523852078072 : Int) * 40176608494870603169164179211882114289577081214668843687047252462196830036420781115887524892255825181452472607222047576322797638029274069588503129846846318444544 + (321285846901215163718465889722485434379053700690438339577015584825257145208539562753908603626741757261487540199821048294551914701521680038809455557 : Int) * 49241899367902624875482569876039596455211563042450673332877695458466418593803293583696445786412482258307574676140908889479109776453350561685) * (46403982811575546660384626989723842004461528802942514458539576593837338692066002188850091250555478084577605861341464950652831271923811550374721114973107497803448320 : Int) = (7256344525124615128459024781605395312925031729918211305334689039945993805243274819796368708138202170887904253848911243684461667796523913288726751388729105084307919 : Int) * 49241899367902624875482569876039596455211563042450673332877695458466418593803293583696445786412482258307574676140908889479109776453350561685 * 40176608494870603169164179211882114289577081214668843687047252462196830036420781115887524892255825181452472607222047576322797638029274069588503129846846318444544 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogP6) / ((1 : Rat) - (q11EdgeS005G029082F00LogY ^ 2))))) = N3.frac (7256344525124615128459024781605395312925031729918211305334689039945993805243274819796368708138202170887904253848911243684461667796523913288726751388729105084307919) (46403982811575546660384626989723842004461528802942514458539576593837338692066002188850091250555478084577605861341464950652831271923811550374721114973107497803448320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (46403982811575546660384626989723842004461528802942514458539576593837338692066002188850091250555478084577605861341464950652831271923811550374721114973107497803448320 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1285617849333 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (46403982811575546660384626989723842004461528802942514458539576593837338692066002188850091250555478084577605861341464950652831271923811550374721114973107497803448320 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((7256344525124615128459024781605395312925031729918211305334689039945993805243274819796368708138202170887904253848911243684461667796523913288726751388729105084307919 : Int) * 1285617849333 + (1 : Int) * 46403982811575546660384626989723842004461528802942514458539576593837338692066002188850091250555478084577605861341464950652831271923811550374721114973107497803448320) * (46403982811575546660384626989723842004461528802942514458539576593837338692066002188850091250555478084577605861341464950652831271923811550374721114973107497803448320 : Int) = (7256344525160709822411547848647998612736978369410677855440863828495606865264516162802172476321508901289027003709708898305151245638534102936097164023534063915882959 : Int) * 46403982811575546660384626989723842004461528802942514458539576593837338692066002188850091250555478084577605861341464950652831271923811550374721114973107497803448320 * 1285617849333 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogP6) / ((1 : Rat) - (q11EdgeS005G029082F00LogY ^ 2))))) + ((q11EdgeS005G029082F00LogUp - q11EdgeS005G029082F00LogDown) / q11EdgeS005G029082F00LogDown)) = N3.frac (7256344525160709822411547848647998612736978369410677855440863828495606865264516162802172476321508901289027003709708898305151245638534102936097164023534063915882959) (46403982811575546660384626989723842004461528802942514458539576593837338692066002188850091250555478084577605861341464950652831271923811550374721114973107497803448320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G029082F00LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (46403982811575546660384626989723842004461528802942514458539576593837338692066002188850091250555478084577605861341464950652831271923811550374721114973107497803448320 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (4425428658635668436087095927212127876707222824377299733976323756583913678366279810795792698913142975290070139059206481042178275291806368863556014535246610432000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((7256344525160709822411547848647998612736978369410677855440863828495606865264516162802172476321508901289027003709708898305151245638534102936097164023534063915882959 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 46403982811575546660384626989723842004461528802942514458539576593837338692066002188850091250555478084577605861341464950652831271923811550374721114973107497803448320) * (4425428658635668436087095927212127876707222824377299733976323756583913678366279810795792698913142975290070139059206481042178275291806368863556014535246610432000000000000000000000 : Int) = (-2375454457038406774120454134812446825734341023388665579189450691649216581499323003537160815750652101450797428076149803074514131545699051929668526032552992920125326898125850428769 : Int) * 46403982811575546660384626989723842004461528802942514458539576593837338692066002188850091250555478084577605861341464950652831271923811550374721114973107497803448320 * 1000000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogP6) / ((1 : Rat) - (q11EdgeS005G029082F00LogY ^ 2))))) + ((q11EdgeS005G029082F00LogUp - q11EdgeS005G029082F00LogDown) / q11EdgeS005G029082F00LogDown)) + ((q11EdgeS005G029082F00LogK : Rat) * L2.lo)) = N3.frac (-2375454457038406774120454134812446825734341023388665579189450691649216581499323003537160815750652101450797428076149803074514131545699051929668526032552992920125326898125850428769) (4425428658635668436087095927212127876707222824377299733976323756583913678366279810795792698913142975290070139059206481042178275291806368863556014535246610432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4425428658635668436087095927212127876707222824377299733976323756583913678366279810795792698913142975290070139059206481042178275291806368863556014535246610432000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-590189108952 : Int) * 4425428658635668436087095927212127876707222824377299733976323756583913678366279810795792698913142975290070139059206481042178275291806368863556014535246610432000000000000000000000 ≤ (-2375454457041919811258941841653187840470286744808534621219711848677126669130617946736802313674058155133539605521621296692823988945154319790174942256805543066637018097902796257951 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-2375454457041919811258941841653187840470286744808534621219711848677126669130617946736802313674058155133539605521621296692823988945154319790174942256805543066637018097902796257951 : Int) * 1099511627776 < ((-590189108952 : Int)+1) * 4425428658635668436087095927212127876707222824377299733976323756583913678366279810795792698913142975290070139059206481042178275291806368863556014535246610432000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogP6) / ((1 : Rat) - (q11EdgeS005G029082F00LogY ^ 2))))) + ((q11EdgeS005G029082F00LogK : Rat) * L2.hi))) = N3.frac (-590189108952) 1099511627776 := root129_rdn_cert (-590189108952 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4425428658635668436087095927212127876707222824377299733976323756583913678366279810795792698913142975290070139059206481042178275291806368863556014535246610432000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-590189108950 : Int)-1) * 4425428658635668436087095927212127876707222824377299733976323756583913678366279810795792698913142975290070139059206481042178275291806368863556014535246610432000000000000000000000 < (-2375454457038406774120454134812446825734341023388665579189450691649216581499323003537160815750652101450797428076149803074514131545699051929668526032552992920125326898125850428769 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-2375454457038406774120454134812446825734341023388665579189450691649216581499323003537160815750652101450797428076149803074514131545699051929668526032552992920125326898125850428769 : Int) * 1099511627776 ≤ (-590189108950 : Int) * 4425428658635668436087095927212127876707222824377299733976323756583913678366279810795792698913142975290070139059206481042178275291806368863556014535246610432000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogP6) / ((1 : Rat) - (q11EdgeS005G029082F00LogY ^ 2))))) + ((q11EdgeS005G029082F00LogUp - q11EdgeS005G029082F00LogDown) / q11EdgeS005G029082F00LogDown)) + ((q11EdgeS005G029082F00LogK : Rat) * L2.lo))) = N3.frac (-590189108950) 1099511627776 := root129_rup_cert (-590189108950 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G029082F00LogPositive.lo = N3.frac (-73773638619) (137438953472) := by simp only [q11EdgeS005G029082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G029082F00LogPositive.hi = N3.frac (-295094554475) (549755813888) := by simp only [q11EdgeS005G029082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-590189108952 : Int) * 137438953472 = (-73773638619 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogP6) / ((1 : Rat) - (q11EdgeS005G029082F00LogY ^ 2))))) + ((q11EdgeS005G029082F00LogK : Rat) * L2.hi))) = q11EdgeS005G029082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-590189108950 : Int) * 549755813888 = (-295094554475 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G029082F00LogY * q11EdgeS005G029082F00LogP6) / ((1 : Rat) - (q11EdgeS005G029082F00LogY ^ 2))))) + ((q11EdgeS005G029082F00LogUp - q11EdgeS005G029082F00LogDown) / q11EdgeS005G029082F00LogDown)) + ((q11EdgeS005G029082F00LogK : Rat) * L2.lo))) = q11EdgeS005G029082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G029082F00LogValue : QI := ⟨((-73773638619 : Rat) / 137438953472), ((-295094554475 : Rat) / 549755813888)⟩
theorem q11EdgeS005G029082F00LogValue_exact : logI q11EdgeS005G029082F00LogArgument = q11EdgeS005G029082F00LogValue := by
  refine q11LogI082_exact q11EdgeS005G029082F00LogArgument q11EdgeS005G029082F00LogK q11EdgeS005G029082F00LogPositive q11EdgeS005G029082F00LogValue q11EdgeS005G029082F00LogK_exact q11EdgeS005G029082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082F00LogArgument = N3.frac (2164994540664668095561202470715618121) (3703179249987585076227111978025000000) := by simp only [q11EdgeS005G029082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (3703179249987585076227111978025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 3703179249987585076227111978025000000 < (2164994540664668095561202470715618121 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G029082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G029082F00LogPositive.lo = N3.frac (-73773638619) (137438953472) := by simp only [q11EdgeS005G029082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G029082F00LogPositive.hi = N3.frac (-295094554475) (549755813888) := by simp only [q11EdgeS005G029082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G029082F00LogValue.lo = N3.frac (-73773638619) (137438953472) := by simp only [q11EdgeS005G029082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G029082F00LogValue.hi = N3.frac (-295094554475) (549755813888) := by simp only [q11EdgeS005G029082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-73773638619 : Int) * 137438953472 = (-73773638619 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G029082F00LogPositive.lo = q11EdgeS005G029082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-295094554475 : Int) * 549755813888 = (-295094554475 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G029082F00LogPositive.hi = q11EdgeS005G029082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G029082F00AtanMagnitude : Rat := ((330905916487925087 : Rat) / 362016882750000000)
def q11EdgeS005G029082F00AtanReduced : Rat := ((330905916487925087 : Rat) / 362016882750000000)
def q11EdgeS005G029082F00AtanRatio : Rat := ((237573017701700348 : Rat) / 2440785280463775261)
def q11EdgeS005G029082F00AtanDown : Rat := ((53510297997 : Rat) / 549755813888)
def q11EdgeS005G029082F00AtanUp : Rat := ((107020595995 : Rat) / 1099511627776)
def q11EdgeS005G029082F00AtanIndex : Nat := 3
theorem q11EdgeS005G029082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G029082F00AtanArgument = q11EdgeS005G029082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G029082F00AtanArgument = N3.frac (330905916487925087) (362016882750000000) := by simp only [q11EdgeS005G029082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (362016882750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 362016882750000000 ≤ (330905916487925087 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G029082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G029082F00AtanMagnitude = N3.frac (330905916487925087) (362016882750000000) := by simp only [q11EdgeS005G029082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (362016882750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (362016882750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (330905916487925087 : Int) * 362016882750000000 = (330905916487925087 : Int) * 362016882750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G029082F00AtanArgument = q11EdgeS005G029082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G029082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G029082F00AtanMagnitude = q11EdgeS005G029082F00AtanReduced := by
  have hBridge1 : q11EdgeS005G029082F00AtanMagnitude = N3.frac (330905916487925087) (362016882750000000) := by simp only [q11EdgeS005G029082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (362016882750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (330905916487925087 : Int) * 1 ≤ (1 : Int) * 362016882750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G029082F00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G029082F00AtanReduced = N3.frac (330905916487925087) (362016882750000000) := by simp only [q11EdgeS005G029082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (362016882750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (362016882750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (330905916487925087 : Int) * 362016882750000000 = (330905916487925087 : Int) * 362016882750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G029082F00AtanMagnitude = q11EdgeS005G029082F00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G029082F00AtanIndex_exact : atIdx q11EdgeS005G029082F00AtanReduced = q11EdgeS005G029082F00AtanIndex := by
  have hBridge1 : q11EdgeS005G029082F00AtanReduced = N3.frac (330905916487925087) (362016882750000000) := by simp only [q11EdgeS005G029082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (362016882750000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 362016882750000000 ≤ (330905916487925087 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G029082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (362016882750000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 362016882750000000 ≤ (330905916487925087 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G029082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (362016882750000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 362016882750000000 ≤ (330905916487925087 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G029082F00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G029082F00AtanIndex]
theorem q11EdgeS005G029082F00AtanRatio_exact : (q11EdgeS005G029082F00AtanReduced - (q11EdgeS005G029082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G029082F00AtanReduced * ((q11EdgeS005G029082F00AtanIndex : Rat) / 4)) = q11EdgeS005G029082F00AtanRatio := by
  have hBridge1 : q11EdgeS005G029082F00AtanReduced = N3.frac (330905916487925087) (362016882750000000) := by simp only [q11EdgeS005G029082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G029082F00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G029082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G029082F00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G029082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (362016882750000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (362016882750000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((330905916487925087 : Int) * 4 - (3 : Int) * 362016882750000000) * (362016882750000000 : Int) = (59393254425425087 : Int) * 362016882750000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G029082F00AtanReduced - ((q11EdgeS005G029082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (59393254425425087) (362016882750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (362016882750000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (482689177000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (330905916487925087 : Int) * (3 : Int) * (482689177000000000 : Int) = (330905916487925087 : Int) * 362016882750000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G029082F00AtanReduced * ((q11EdgeS005G029082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (330905916487925087) (482689177000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (482689177000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (482689177000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 482689177000000000 + (330905916487925087 : Int) * 1) * (482689177000000000 : Int) = (813595093487925087 : Int) * 1 * 482689177000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G029082F00AtanReduced * ((q11EdgeS005G029082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (813595093487925087) (482689177000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (362016882750000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (482689177000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2440785280463775261 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (813595093487925087 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (59393254425425087 : Int) * 482689177000000000 * (2440785280463775261 : Int) = (237573017701700348 : Int) * 362016882750000000 * (813595093487925087 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G029082F00AtanReduced - ((q11EdgeS005G029082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G029082F00AtanReduced * ((q11EdgeS005G029082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (237573017701700348) (2440785280463775261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G029082F00AtanRatio = N3.frac (237573017701700348) (2440785280463775261) := by simp only [q11EdgeS005G029082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (2440785280463775261 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (2440785280463775261 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (237573017701700348 : Int) * 2440785280463775261 = (237573017701700348 : Int) * 2440785280463775261 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G029082F00AtanReduced - ((q11EdgeS005G029082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G029082F00AtanReduced * ((q11EdgeS005G029082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G029082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G029082F00AtanDown_exact : rdn q11EdgeS005G029082F00AtanRatio = q11EdgeS005G029082F00AtanDown := by
  have hBridge1 : q11EdgeS005G029082F00AtanRatio = N3.frac (237573017701700348) (2440785280463775261) := by simp only [q11EdgeS005G029082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2440785280463775261 : Nat) := by decide +kernel
  have hInt3 : (107020595994 : Int) * 2440785280463775261 ≤ (237573017701700348 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (237573017701700348 : Int) * 1099511627776 < ((107020595994 : Int)+1) * 2440785280463775261 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G029082F00AtanRatio) = N3.frac (107020595994) 1099511627776 := root129_rdn_cert (107020595994 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G029082F00AtanDown = N3.frac (53510297997) (549755813888) := by simp only [q11EdgeS005G029082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (107020595994 : Int) * 549755813888 = (53510297997 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G029082F00AtanRatio) = q11EdgeS005G029082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G029082F00AtanUp_exact : rup q11EdgeS005G029082F00AtanRatio = q11EdgeS005G029082F00AtanUp := by
  have hBridge1 : q11EdgeS005G029082F00AtanRatio = N3.frac (237573017701700348) (2440785280463775261) := by simp only [q11EdgeS005G029082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2440785280463775261 : Nat) := by decide +kernel
  have hInt3 : ((107020595995 : Int)-1) * 2440785280463775261 < (237573017701700348 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (237573017701700348 : Int) * 1099511627776 ≤ (107020595995 : Int) * 2440785280463775261 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G029082F00AtanRatio) = N3.frac (107020595995) 1099511627776 := root129_rup_cert (107020595995 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G029082F00AtanUp = N3.frac (107020595995) (1099511627776) := by simp only [q11EdgeS005G029082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (107020595995 : Int) * 1099511627776 = (107020595995 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G029082F00AtanRatio) = q11EdgeS005G029082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G029082F00AtanH0 : Rat := ((967816739050925813329114689553982486022597509608772675105008103972778179190020273089892621317461311101634929326320041093 : Rat) / (385 * 2 ^ 390))
def q11EdgeS005G029082F00AtanH1 : Rat := ((3194186712330722625684080662189085723824560455031525281561775944882859639557842536860290901703049 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS005G029082F00AtanH2 : Rat := ((2111457825433049940438888497449395348765995179034904312032568916702074293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G029082F00AtanH3 : Rat := ((997435831829194435777926242051082633977211657975 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G029082F00AtanH4 : Rat := ((3298775836014680550533903 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G029082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G029082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G029082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G029082F00AtanP1 : Rat := ((2863351991727742212009 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G029082F00AtanP2 : Rat := ((8198784628531228304911037246977752303816081 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G029082F00AtanP3 : Rat := ((23476006295851689633895277038358655555910791540757281598845516729 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G029082F00AtanP4 : Rat := ((67220069385039951304808421688051924053053371113563156924346763017123505964035074198561 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G029082F00AtanP5 : Rat := ((192474719557731172168833676609449984245926116783700485448292575621335056280460579074898557581472225024719049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G029082F00AtanP6 : Rat := ((551122871602868169439148913479038179630864474859487775430988925832535350453636134922402612675228375417353367444060604423018859441 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G029082F00AtanH6_exact : hsum (-q11EdgeS005G029082F00AtanDown ^ 2) 6 0 = q11EdgeS005G029082F00AtanH6 := by
  have hBridge1 : q11EdgeS005G029082F00AtanDown = N3.frac (53510297997) (549755813888) := by simp only [q11EdgeS005G029082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53510297997 : Int) * (53510297997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2863351991727742212009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082F00AtanDown * q11EdgeS005G029082F00AtanDown) = N3.frac (2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F00AtanDown ^ 2) = (q11EdgeS005G029082F00AtanDown * q11EdgeS005G029082F00AtanDown) := pow_two q11EdgeS005G029082F00AtanDown
  have hBridge8 : (q11EdgeS005G029082F00AtanDown ^ 2) = N3.frac (2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082F00AtanDown ^ 2)) = N3.frac (-2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G029082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G029082F00AtanH5_exact : hsum (-q11EdgeS005G029082F00AtanDown ^ 2) 5 1 = q11EdgeS005G029082F00AtanH5 := by
  have hBridge1 : q11EdgeS005G029082F00AtanDown = N3.frac (53510297997) (549755813888) := by simp only [q11EdgeS005G029082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53510297997 : Int) * (53510297997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2863351991727742212009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082F00AtanDown * q11EdgeS005G029082F00AtanDown) = N3.frac (2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F00AtanDown ^ 2) = (q11EdgeS005G029082F00AtanDown * q11EdgeS005G029082F00AtanDown) := pow_two q11EdgeS005G029082F00AtanDown
  have hBridge8 : (q11EdgeS005G029082F00AtanDown ^ 2) = N3.frac (2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082F00AtanDown ^ 2)) = N3.frac (-2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G029082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2863351991727742212009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G029082F00AtanDown ^ 2)) * q11EdgeS005G029082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G029082F00AtanDown ^ 2)) * q11EdgeS005G029082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G029082F00AtanDown ^ 2)) * q11EdgeS005G029082F00AtanH6)) = q11EdgeS005G029082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082F00AtanDown ^ 2) 5 0 q11EdgeS005G029082F00AtanH6 q11EdgeS005G029082F00AtanH5 q11EdgeS005G029082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1c32aa411ac442e8 : q11EdgeS005G029082F00AtanH4 = N3.frac (3298775836014680550533903) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G029082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F00AtanH4_exact : hsum (-q11EdgeS005G029082F00AtanDown ^ 2) 4 2 = q11EdgeS005G029082F00AtanH4 := by
  have hBridge1 : q11EdgeS005G029082F00AtanDown = N3.frac (53510297997) (549755813888) := by simp only [q11EdgeS005G029082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53510297997 : Int) * (53510297997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2863351991727742212009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082F00AtanDown * q11EdgeS005G029082F00AtanDown) = N3.frac (2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F00AtanDown ^ 2) = (q11EdgeS005G029082F00AtanDown * q11EdgeS005G029082F00AtanDown) := pow_two q11EdgeS005G029082F00AtanDown
  have hBridge8 : (q11EdgeS005G029082F00AtanDown ^ 2) = N3.frac (2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082F00AtanDown ^ 2)) = N3.frac (-2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082F00AtanH4 = N3.frac (3298775836014680550533903) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1c32aa411ac442e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G029082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2863351991727742212009 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2863351991727742212009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G029082F00AtanDown ^ 2)) * q11EdgeS005G029082F00AtanH5) = N3.frac (-2863351991727742212009) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2863351991727742212009 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3298775836014680550533903 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G029082F00AtanDown ^ 2)) * q11EdgeS005G029082F00AtanH5)) = N3.frac (3298775836014680550533903) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3298775836014680550533903 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3298775836014680550533903 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G029082F00AtanDown ^ 2)) * q11EdgeS005G029082F00AtanH5)) = q11EdgeS005G029082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082F00AtanDown ^ 2) 4 1 q11EdgeS005G029082F00AtanH5 q11EdgeS005G029082F00AtanH4 q11EdgeS005G029082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_28a255f1459cbab7 : q11EdgeS005G029082F00AtanH3 = N3.frac (997435831829194435777926242051082633977211657975) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G029082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F00AtanH3_exact : hsum (-q11EdgeS005G029082F00AtanDown ^ 2) 3 3 = q11EdgeS005G029082F00AtanH3 := by
  have hBridge1 : q11EdgeS005G029082F00AtanDown = N3.frac (53510297997) (549755813888) := by simp only [q11EdgeS005G029082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53510297997 : Int) * (53510297997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2863351991727742212009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082F00AtanDown * q11EdgeS005G029082F00AtanDown) = N3.frac (2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F00AtanDown ^ 2) = (q11EdgeS005G029082F00AtanDown * q11EdgeS005G029082F00AtanDown) := pow_two q11EdgeS005G029082F00AtanDown
  have hBridge8 : (q11EdgeS005G029082F00AtanDown ^ 2) = N3.frac (2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082F00AtanDown ^ 2)) = N3.frac (-2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082F00AtanH3 = N3.frac (997435831829194435777926242051082633977211657975) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_28a255f1459cbab7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082F00AtanH4 = N3.frac (3298775836014680550533903) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1c32aa411ac442e8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2863351991727742212009 : Int) * (3298775836014680550533903 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1049506262257331498158154348765991719463137903 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082F00AtanDown ^ 2)) * q11EdgeS005G029082F00AtanH4) = N3.frac (-1049506262257331498158154348765991719463137903) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1049506262257331498158154348765991719463137903 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (997435831829194435777926242051082633977211657975 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G029082F00AtanDown ^ 2)) * q11EdgeS005G029082F00AtanH4)) = N3.frac (997435831829194435777926242051082633977211657975) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (997435831829194435777926242051082633977211657975 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (997435831829194435777926242051082633977211657975 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G029082F00AtanDown ^ 2)) * q11EdgeS005G029082F00AtanH4)) = q11EdgeS005G029082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082F00AtanDown ^ 2) 3 2 q11EdgeS005G029082F00AtanH4 q11EdgeS005G029082F00AtanH3 q11EdgeS005G029082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cd459af6a7ddc8c4 : q11EdgeS005G029082F00AtanH2 = N3.frac (2111457825433049940438888497449395348765995179034904312032568916702074293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G029082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F00AtanH2_exact : hsum (-q11EdgeS005G029082F00AtanDown ^ 2) 2 4 = q11EdgeS005G029082F00AtanH2 := by
  have hBridge1 : q11EdgeS005G029082F00AtanDown = N3.frac (53510297997) (549755813888) := by simp only [q11EdgeS005G029082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53510297997 : Int) * (53510297997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2863351991727742212009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082F00AtanDown * q11EdgeS005G029082F00AtanDown) = N3.frac (2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F00AtanDown ^ 2) = (q11EdgeS005G029082F00AtanDown * q11EdgeS005G029082F00AtanDown) := pow_two q11EdgeS005G029082F00AtanDown
  have hBridge8 : (q11EdgeS005G029082F00AtanDown ^ 2) = N3.frac (2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082F00AtanDown ^ 2)) = N3.frac (-2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082F00AtanH2 = N3.frac (2111457825433049940438888497449395348765995179034904312032568916702074293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cd459af6a7ddc8c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082F00AtanH3 = N3.frac (997435831829194435777926242051082633977211657975) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_28a255f1459cbab7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2863351991727742212009 : Int) * (997435831829194435777926242051082633977211657975 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-2856009875688741218203261626385698117789276878714949391497708845621775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082F00AtanDown ^ 2)) * q11EdgeS005G029082F00AtanH3) = N3.frac (-2856009875688741218203261626385698117789276878714949391497708845621775) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-2856009875688741218203261626385698117789276878714949391497708845621775 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2111457825433049940438888497449395348765995179034904312032568916702074293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G029082F00AtanDown ^ 2)) * q11EdgeS005G029082F00AtanH3)) = N3.frac (2111457825433049940438888497449395348765995179034904312032568916702074293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2111457825433049940438888497449395348765995179034904312032568916702074293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2111457825433049940438888497449395348765995179034904312032568916702074293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G029082F00AtanDown ^ 2)) * q11EdgeS005G029082F00AtanH3)) = q11EdgeS005G029082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082F00AtanDown ^ 2) 2 3 q11EdgeS005G029082F00AtanH3 q11EdgeS005G029082F00AtanH2 q11EdgeS005G029082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_81a63bed1cbe3b04 : q11EdgeS005G029082F00AtanH1 = N3.frac (3194186712330722625684080662189085723824560455031525281561775944882859639557842536860290901703049) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G029082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F00AtanH1_exact : hsum (-q11EdgeS005G029082F00AtanDown ^ 2) 1 5 = q11EdgeS005G029082F00AtanH1 := by
  have hBridge1 : q11EdgeS005G029082F00AtanDown = N3.frac (53510297997) (549755813888) := by simp only [q11EdgeS005G029082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53510297997 : Int) * (53510297997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2863351991727742212009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082F00AtanDown * q11EdgeS005G029082F00AtanDown) = N3.frac (2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F00AtanDown ^ 2) = (q11EdgeS005G029082F00AtanDown * q11EdgeS005G029082F00AtanDown) := pow_two q11EdgeS005G029082F00AtanDown
  have hBridge8 : (q11EdgeS005G029082F00AtanDown ^ 2) = N3.frac (2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082F00AtanDown ^ 2)) = N3.frac (-2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082F00AtanH1 = N3.frac (3194186712330722625684080662189085723824560455031525281561775944882859639557842536860290901703049) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_81a63bed1cbe3b04
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082F00AtanH2 = N3.frac (2111457825433049940438888497449395348765995179034904312032568916702074293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cd459af6a7ddc8c4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2863351991727742212009 : Int) * (2111457825433049940438888497449395348765995179034904312032568916702074293 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-6045846969902850972602483534989087009054381014636516080464032710341831638982971774226474784637 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082F00AtanDown ^ 2)) * q11EdgeS005G029082F00AtanH2) = N3.frac (-6045846969902850972602483534989087009054381014636516080464032710341831638982971774226474784637) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-6045846969902850972602483534989087009054381014636516080464032710341831638982971774226474784637 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3194186712330722625684080662189085723824560455031525281561775944882859639557842536860290901703049 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G029082F00AtanDown ^ 2)) * q11EdgeS005G029082F00AtanH2)) = N3.frac (3194186712330722625684080662189085723824560455031525281561775944882859639557842536860290901703049) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3194186712330722625684080662189085723824560455031525281561775944882859639557842536860290901703049 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3194186712330722625684080662189085723824560455031525281561775944882859639557842536860290901703049 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G029082F00AtanDown ^ 2)) * q11EdgeS005G029082F00AtanH2)) = q11EdgeS005G029082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082F00AtanDown ^ 2) 1 4 q11EdgeS005G029082F00AtanH2 q11EdgeS005G029082F00AtanH1 q11EdgeS005G029082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c852d3c3c5ba1bc5 : q11EdgeS005G029082F00AtanH0 = N3.frac (967816739050925813329114689553982486022597509608772675105008103972778179190020273089892621317461311101634929326320041093) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G029082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F00AtanH0_exact : hsum (-q11EdgeS005G029082F00AtanDown ^ 2) 0 6 = q11EdgeS005G029082F00AtanH0 := by
  have hBridge1 : q11EdgeS005G029082F00AtanDown = N3.frac (53510297997) (549755813888) := by simp only [q11EdgeS005G029082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53510297997 : Int) * (53510297997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2863351991727742212009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G029082F00AtanDown * q11EdgeS005G029082F00AtanDown) = N3.frac (2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G029082F00AtanDown ^ 2) = (q11EdgeS005G029082F00AtanDown * q11EdgeS005G029082F00AtanDown) := pow_two q11EdgeS005G029082F00AtanDown
  have hBridge8 : (q11EdgeS005G029082F00AtanDown ^ 2) = N3.frac (2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G029082F00AtanDown ^ 2)) = N3.frac (-2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G029082F00AtanH0 = N3.frac (967816739050925813329114689553982486022597509608772675105008103972778179190020273089892621317461311101634929326320041093) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c852d3c3c5ba1bc5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G029082F00AtanH1 = N3.frac (3194186712330722625684080662189085723824560455031525281561775944882859639557842536860290901703049) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_81a63bed1cbe3b04
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2863351991727742212009 : Int) * (3194186712330722625684080662189085723824560455031525281561775944882859639557842536860290901703049 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-3048693628234154461440858513556158134567266015495930793237845507836405259670996375354899202903010287840384354839905147 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G029082F00AtanDown ^ 2)) * q11EdgeS005G029082F00AtanH1) = N3.frac (-3048693628234154461440858513556158134567266015495930793237845507836405259670996375354899202903010287840384354839905147) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-3048693628234154461440858513556158134567266015495930793237845507836405259670996375354899202903010287840384354839905147 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (967816739050925813329114689553982486022597509608772675105008103972778179190020273089892621317461311101634929326320041093 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G029082F00AtanDown ^ 2)) * q11EdgeS005G029082F00AtanH1)) = N3.frac (967816739050925813329114689553982486022597509608772675105008103972778179190020273089892621317461311101634929326320041093) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (967816739050925813329114689553982486022597509608772675105008103972778179190020273089892621317461311101634929326320041093 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (967816739050925813329114689553982486022597509608772675105008103972778179190020273089892621317461311101634929326320041093 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G029082F00AtanDown ^ 2)) * q11EdgeS005G029082F00AtanH1)) = q11EdgeS005G029082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G029082F00AtanDown ^ 2) 0 5 q11EdgeS005G029082F00AtanH1 q11EdgeS005G029082F00AtanH0 q11EdgeS005G029082F00AtanH1_exact hBridge33
theorem q11EdgeS005G029082F00AtanP0_exact : (q11EdgeS005G029082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G029082F00AtanP0 := by
  have hBridge1 : q11EdgeS005G029082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G029082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1382591d9efc3d85 : q11EdgeS005G029082F00AtanP1 = N3.frac (2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G029082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F00AtanP1_exact : (q11EdgeS005G029082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G029082F00AtanP1 := by
  have hBridge1 : q11EdgeS005G029082F00AtanP1 = N3.frac (2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1382591d9efc3d85
  have hBridge2 : q11EdgeS005G029082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G029082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G029082F00AtanDown = N3.frac (53510297997) (549755813888) := by simp only [q11EdgeS005G029082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53510297997 : Int) * (53510297997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2863351991727742212009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G029082F00AtanDown * q11EdgeS005G029082F00AtanDown) = N3.frac (2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F00AtanDown ^ 2) = (q11EdgeS005G029082F00AtanDown * q11EdgeS005G029082F00AtanDown) := pow_two q11EdgeS005G029082F00AtanDown
  have hBridge10 : (q11EdgeS005G029082F00AtanDown ^ 2) = N3.frac (2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2863351991727742212009 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2863351991727742212009 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082F00AtanP0 * (q11EdgeS005G029082F00AtanDown ^ 2)) = N3.frac (2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2863351991727742212009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2863351991727742212009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082F00AtanP0 * (q11EdgeS005G029082F00AtanDown ^ 2)) = q11EdgeS005G029082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F00AtanDown ^ 2) 0 q11EdgeS005G029082F00AtanP0 q11EdgeS005G029082F00AtanP1 q11EdgeS005G029082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d9747de8b07878c1 : q11EdgeS005G029082F00AtanP2 = N3.frac (8198784628531228304911037246977752303816081) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G029082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F00AtanP2_exact : (q11EdgeS005G029082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G029082F00AtanP2 := by
  have hBridge1 : q11EdgeS005G029082F00AtanP2 = N3.frac (8198784628531228304911037246977752303816081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d9747de8b07878c1
  have hBridge2 : q11EdgeS005G029082F00AtanP1 = N3.frac (2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1382591d9efc3d85
  have hBridge3 : q11EdgeS005G029082F00AtanDown = N3.frac (53510297997) (549755813888) := by simp only [q11EdgeS005G029082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53510297997 : Int) * (53510297997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2863351991727742212009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G029082F00AtanDown * q11EdgeS005G029082F00AtanDown) = N3.frac (2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F00AtanDown ^ 2) = (q11EdgeS005G029082F00AtanDown * q11EdgeS005G029082F00AtanDown) := pow_two q11EdgeS005G029082F00AtanDown
  have hBridge10 : (q11EdgeS005G029082F00AtanDown ^ 2) = N3.frac (2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2863351991727742212009 : Int) * (2863351991727742212009 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (8198784628531228304911037246977752303816081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082F00AtanP1 * (q11EdgeS005G029082F00AtanDown ^ 2)) = N3.frac (8198784628531228304911037246977752303816081) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8198784628531228304911037246977752303816081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (8198784628531228304911037246977752303816081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082F00AtanP1 * (q11EdgeS005G029082F00AtanDown ^ 2)) = q11EdgeS005G029082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F00AtanDown ^ 2) 1 q11EdgeS005G029082F00AtanP1 q11EdgeS005G029082F00AtanP2 q11EdgeS005G029082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_600f8b8510eb5efa : q11EdgeS005G029082F00AtanP3 = N3.frac (23476006295851689633895277038358655555910791540757281598845516729) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G029082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F00AtanP3_exact : (q11EdgeS005G029082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G029082F00AtanP3 := by
  have hBridge1 : q11EdgeS005G029082F00AtanP3 = N3.frac (23476006295851689633895277038358655555910791540757281598845516729) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_600f8b8510eb5efa
  have hBridge2 : q11EdgeS005G029082F00AtanP2 = N3.frac (8198784628531228304911037246977752303816081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d9747de8b07878c1
  have hBridge3 : q11EdgeS005G029082F00AtanDown = N3.frac (53510297997) (549755813888) := by simp only [q11EdgeS005G029082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53510297997 : Int) * (53510297997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2863351991727742212009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G029082F00AtanDown * q11EdgeS005G029082F00AtanDown) = N3.frac (2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F00AtanDown ^ 2) = (q11EdgeS005G029082F00AtanDown * q11EdgeS005G029082F00AtanDown) := pow_two q11EdgeS005G029082F00AtanDown
  have hBridge10 : (q11EdgeS005G029082F00AtanDown ^ 2) = N3.frac (2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8198784628531228304911037246977752303816081 : Int) * (2863351991727742212009 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (23476006295851689633895277038358655555910791540757281598845516729 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082F00AtanP2 * (q11EdgeS005G029082F00AtanDown ^ 2)) = N3.frac (23476006295851689633895277038358655555910791540757281598845516729) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23476006295851689633895277038358655555910791540757281598845516729 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (23476006295851689633895277038358655555910791540757281598845516729 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082F00AtanP2 * (q11EdgeS005G029082F00AtanDown ^ 2)) = q11EdgeS005G029082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F00AtanDown ^ 2) 2 q11EdgeS005G029082F00AtanP2 q11EdgeS005G029082F00AtanP3 q11EdgeS005G029082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f75954d5f0a5df65 : q11EdgeS005G029082F00AtanP4 = N3.frac (67220069385039951304808421688051924053053371113563156924346763017123505964035074198561) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G029082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F00AtanP4_exact : (q11EdgeS005G029082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G029082F00AtanP4 := by
  have hBridge1 : q11EdgeS005G029082F00AtanP4 = N3.frac (67220069385039951304808421688051924053053371113563156924346763017123505964035074198561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f75954d5f0a5df65
  have hBridge2 : q11EdgeS005G029082F00AtanP3 = N3.frac (23476006295851689633895277038358655555910791540757281598845516729) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_600f8b8510eb5efa
  have hBridge3 : q11EdgeS005G029082F00AtanDown = N3.frac (53510297997) (549755813888) := by simp only [q11EdgeS005G029082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53510297997 : Int) * (53510297997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2863351991727742212009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G029082F00AtanDown * q11EdgeS005G029082F00AtanDown) = N3.frac (2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F00AtanDown ^ 2) = (q11EdgeS005G029082F00AtanDown * q11EdgeS005G029082F00AtanDown) := pow_two q11EdgeS005G029082F00AtanDown
  have hBridge10 : (q11EdgeS005G029082F00AtanDown ^ 2) = N3.frac (2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23476006295851689633895277038358655555910791540757281598845516729 : Int) * (2863351991727742212009 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (67220069385039951304808421688051924053053371113563156924346763017123505964035074198561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082F00AtanP3 * (q11EdgeS005G029082F00AtanDown ^ 2)) = N3.frac (67220069385039951304808421688051924053053371113563156924346763017123505964035074198561) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67220069385039951304808421688051924053053371113563156924346763017123505964035074198561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (67220069385039951304808421688051924053053371113563156924346763017123505964035074198561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082F00AtanP3 * (q11EdgeS005G029082F00AtanDown ^ 2)) = q11EdgeS005G029082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F00AtanDown ^ 2) 3 q11EdgeS005G029082F00AtanP3 q11EdgeS005G029082F00AtanP4 q11EdgeS005G029082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7bb25590fc30706e : q11EdgeS005G029082F00AtanP5 = N3.frac (192474719557731172168833676609449984245926116783700485448292575621335056280460579074898557581472225024719049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G029082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F00AtanP5_exact : (q11EdgeS005G029082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G029082F00AtanP5 := by
  have hBridge1 : q11EdgeS005G029082F00AtanP5 = N3.frac (192474719557731172168833676609449984245926116783700485448292575621335056280460579074898557581472225024719049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7bb25590fc30706e
  have hBridge2 : q11EdgeS005G029082F00AtanP4 = N3.frac (67220069385039951304808421688051924053053371113563156924346763017123505964035074198561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f75954d5f0a5df65
  have hBridge3 : q11EdgeS005G029082F00AtanDown = N3.frac (53510297997) (549755813888) := by simp only [q11EdgeS005G029082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53510297997 : Int) * (53510297997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2863351991727742212009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G029082F00AtanDown * q11EdgeS005G029082F00AtanDown) = N3.frac (2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F00AtanDown ^ 2) = (q11EdgeS005G029082F00AtanDown * q11EdgeS005G029082F00AtanDown) := pow_two q11EdgeS005G029082F00AtanDown
  have hBridge10 : (q11EdgeS005G029082F00AtanDown ^ 2) = N3.frac (2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (67220069385039951304808421688051924053053371113563156924346763017123505964035074198561 : Int) * (2863351991727742212009 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (192474719557731172168833676609449984245926116783700485448292575621335056280460579074898557581472225024719049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082F00AtanP4 * (q11EdgeS005G029082F00AtanDown ^ 2)) = N3.frac (192474719557731172168833676609449984245926116783700485448292575621335056280460579074898557581472225024719049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (192474719557731172168833676609449984245926116783700485448292575621335056280460579074898557581472225024719049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (192474719557731172168833676609449984245926116783700485448292575621335056280460579074898557581472225024719049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082F00AtanP4 * (q11EdgeS005G029082F00AtanDown ^ 2)) = q11EdgeS005G029082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F00AtanDown ^ 2) 4 q11EdgeS005G029082F00AtanP4 q11EdgeS005G029082F00AtanP5 q11EdgeS005G029082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_06412d1bf02da62c : q11EdgeS005G029082F00AtanP6 = N3.frac (551122871602868169439148913479038179630864474859487775430988925832535350453636134922402612675228375417353367444060604423018859441) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G029082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F00AtanP6_exact : (q11EdgeS005G029082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G029082F00AtanP6 := by
  have hBridge1 : q11EdgeS005G029082F00AtanP6 = N3.frac (551122871602868169439148913479038179630864474859487775430988925832535350453636134922402612675228375417353367444060604423018859441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_06412d1bf02da62c
  have hBridge2 : q11EdgeS005G029082F00AtanP5 = N3.frac (192474719557731172168833676609449984245926116783700485448292575621335056280460579074898557581472225024719049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7bb25590fc30706e
  have hBridge3 : q11EdgeS005G029082F00AtanDown = N3.frac (53510297997) (549755813888) := by simp only [q11EdgeS005G029082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53510297997 : Int) * (53510297997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2863351991727742212009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G029082F00AtanDown * q11EdgeS005G029082F00AtanDown) = N3.frac (2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G029082F00AtanDown ^ 2) = (q11EdgeS005G029082F00AtanDown * q11EdgeS005G029082F00AtanDown) := pow_two q11EdgeS005G029082F00AtanDown
  have hBridge10 : (q11EdgeS005G029082F00AtanDown ^ 2) = N3.frac (2863351991727742212009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (192474719557731172168833676609449984245926116783700485448292575621335056280460579074898557581472225024719049 : Int) * (2863351991727742212009 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (551122871602868169439148913479038179630864474859487775430988925832535350453636134922402612675228375417353367444060604423018859441 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G029082F00AtanP5 * (q11EdgeS005G029082F00AtanDown ^ 2)) = N3.frac (551122871602868169439148913479038179630864474859487775430988925832535350453636134922402612675228375417353367444060604423018859441) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (551122871602868169439148913479038179630864474859487775430988925832535350453636134922402612675228375417353367444060604423018859441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (551122871602868169439148913479038179630864474859487775430988925832535350453636134922402612675228375417353367444060604423018859441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G029082F00AtanP5 * (q11EdgeS005G029082F00AtanDown ^ 2)) = q11EdgeS005G029082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G029082F00AtanDown ^ 2) 5 q11EdgeS005G029082F00AtanP5 q11EdgeS005G029082F00AtanP6 q11EdgeS005G029082F00AtanP5_exact hBridge19
def q11EdgeS005G029082F00AtanSeries : QI := ⟨((15652011582227750270594757345471219432955486735746942848201988599813318655532894674349490869063742770798780942512055105101526202370378024130589913459188559 : Rat) / (385 * 2 ^ 507)), ((15652011582376210066465839324192331661980562778551280260338160241373791264644872266033063348293319799737486929917542854428883659539053244215896753758805169 : Rat) / (385 * 2 ^ 507))⟩
def q11EdgeS005G029082F00AtanShifted : QI := ⟨((11392298309065065219829286885069940746051005067114431819314781899532765094547565523797421201506995736796032010914189357664715104814693789094915605462113669168840046054431 : Rat) / (36716461181640625 * 2 ^ 507)), ((11392298309079223449278787414156838987130271236763937577443654557460228134130553708755244950354613781744929710037124491235553380052967541344122250159512602786400244823009 : Rat) / (36716461181640625 * 2 ^ 507))⟩
def q11EdgeS005G029082F00AtanPositive : QI := ⟨((11392298309065065219829286885069940746051005067114431819314781899532765094547565523797421201506995736796032010914189357664715104814693789094915605462113669168840046054431 : Rat) / (36716461181640625 * 2 ^ 507)), ((11392298309079223449278787414156838987130271236763937577443654557460228134130553708755244950354613781744929710037124491235553380052967541344122250159512602786400244823009 : Rat) / (36716461181640625 * 2 ^ 507))⟩
def q11EdgeS005G029082F00AtanValue : QI := ⟨((814221483507 : Rat) / 1099511627776), ((814221483509 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_bc4264026f0c82a0 : q11EdgeS005G029082F00AtanSeries.lo = N3.frac (15652011582227750270594757345471219432955486735746942848201988599813318655532894674349490869063742770798780942512055105101526202370378024130589913459188559) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G029082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_53349576b1d33dd4 : q11EdgeS005G029082F00AtanSeries.hi = N3.frac (15652011582376210066465839324192331661980562778551280260338160241373791264644872266033063348293319799737486929917542854428883659539053244215896753758805169) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G029082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F00AtanSeries_exact : atser q11EdgeS005G029082F00AtanRatio = q11EdgeS005G029082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G029082F00AtanRatio q11EdgeS005G029082F00AtanDown q11EdgeS005G029082F00AtanUp q11EdgeS005G029082F00AtanH0 q11EdgeS005G029082F00AtanP6 q11EdgeS005G029082F00AtanSeries
    q11EdgeS005G029082F00AtanDown_exact q11EdgeS005G029082F00AtanUp_exact q11EdgeS005G029082F00AtanH0_exact q11EdgeS005G029082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082F00AtanDown = N3.frac (53510297997) (549755813888) := by simp only [q11EdgeS005G029082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G029082F00AtanUp = N3.frac (107020595995) (1099511627776) := by simp only [q11EdgeS005G029082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G029082F00AtanH0 = N3.frac (967816739050925813329114689553982486022597509608772675105008103972778179190020273089892621317461311101634929326320041093) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c852d3c3c5ba1bc5
  have hBridge7 : q11EdgeS005G029082F00AtanP6 = N3.frac (551122871602868169439148913479038179630864474859487775430988925832535350453636134922402612675228375417353367444060604423018859441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_06412d1bf02da62c
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (53510297997 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G029082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (53510297997 : Int) * (967816739050925813329114689553982486022597509608772675105008103972778179190020273089892621317461311101634929326320041093 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (51788162113099827229980521674223745845188080015155496730299846910683319944437048901511474135428829496566809422155419854279715590721 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G029082F00AtanDown * q11EdgeS005G029082F00AtanH0) = N3.frac (51788162113099827229980521674223745845188080015155496730299846910683319944437048901511474135428829496566809422155419854279715590721) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (53510297997 : Int) * (551122871602868169439148913479038179630864474859487775430988925832535350453636134922402612675228375417353367444060604423018859441 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (29490749092431844786594746718322103004987973508452105566090832529705897920810898711905062275462839748612767936983121170403675415038966839677 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G029082F00AtanDown * q11EdgeS005G029082F00AtanP6) = N3.frac (29490749092431844786594746718322103004987973508452105566090832529705897920810898711905062275462839748612767936983121170403675415038966839677) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (29490749092431844786594746718322103004987973508452105566090832529705897920810898711905062275462839748612767936983121170403675415038966839677 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2268519160956295752814980516794007923460613346804008120468525579208145993908530670146543251958679980662520610537163166954128878079920526129 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G029082F00AtanDown * q11EdgeS005G029082F00AtanP6) / (13 : Rat)) = N3.frac (2268519160956295752814980516794007923460613346804008120468525579208145993908530670146543251958679980662520610537163166954128878079920526129) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((51788162113099827229980521674223745845188080015155496730299846910683319944437048901511474135428829496566809422155419854279715590721 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (2268519160956295752814980516794007923460613346804008120468525579208145993908530670146543251958679980662520610537163166954128878079920526129 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (15652011582227750270594757345471219432955486735746942848201988599813318655532894674349490869063742770798780942512055105101526202370378024130589913459188559 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G029082F00AtanDown * q11EdgeS005G029082F00AtanH0) - ((q11EdgeS005G029082F00AtanDown * q11EdgeS005G029082F00AtanP6) / (13 : Rat))) = N3.frac (15652011582227750270594757345471219432955486735746942848201988599813318655532894674349490869063742770798780942512055105101526202370378024130589913459188559) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((51788162113099827229980521674223745845188080015155496730299846910683319944437048901511474135428829496566809422155419854279715590721 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (2268519160956295752814980516794007923460613346804008120468525579208145993908530670146543251958679980662520610537163166954128878079920526129 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (15652011582229497030348693693200886967953418121848007520479027686066079420228884946764800437679755609102789126097165245971639818008932703366711452264307889 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G029082F00AtanDown * q11EdgeS005G029082F00AtanH0) + ((q11EdgeS005G029082F00AtanDown * q11EdgeS005G029082F00AtanP6) / (13 : Rat))) = N3.frac (15652011582229497030348693693200886967953418121848007520479027686066079420228884946764800437679755609102789126097165245971639818008932703366711452264307889) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((107020595995 : Int) * 549755813888 - (53510297997 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G029082F00AtanUp - q11EdgeS005G029082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((15652011582229497030348693693200886967953418121848007520479027686066079420228884946764800437679755609102789126097165245971639818008932703366711452264307889 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 507 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (15652011582376210066465839324192331661980562778551280260338160241373791264644872266033063348293319799737486929917542854428883659539053244215896753758805169 : Int) * ((385 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G029082F00AtanDown * q11EdgeS005G029082F00AtanH0) + ((q11EdgeS005G029082F00AtanDown * q11EdgeS005G029082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G029082F00AtanUp - q11EdgeS005G029082F00AtanDown)) = N3.frac (15652011582376210066465839324192331661980562778551280260338160241373791264644872266033063348293319799737486929917542854428883659539053244215896753758805169) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G029082F00AtanSeries.lo = N3.frac (15652011582227750270594757345471219432955486735746942848201988599813318655532894674349490869063742770798780942512055105101526202370378024130589913459188559) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bc4264026f0c82a0
  have hBridge52 : q11EdgeS005G029082F00AtanSeries.hi = N3.frac (15652011582376210066465839324192331661980562778551280260338160241373791264644872266033063348293319799737486929917542854428883659539053244215896753758805169) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_53349576b1d33dd4
  have hInt53 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (15652011582227750270594757345471219432955486735746942848201988599813318655532894674349490869063742770798780942512055105101526202370378024130589913459188559 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (15652011582227750270594757345471219432955486735746942848201988599813318655532894674349490869063742770798780942512055105101526202370378024130589913459188559 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G029082F00AtanDown * q11EdgeS005G029082F00AtanH0) - ((q11EdgeS005G029082F00AtanDown * q11EdgeS005G029082F00AtanP6) / (13 : Rat))) = q11EdgeS005G029082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (15652011582376210066465839324192331661980562778551280260338160241373791264644872266033063348293319799737486929917542854428883659539053244215896753758805169 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (15652011582376210066465839324192331661980562778551280260338160241373791264644872266033063348293319799737486929917542854428883659539053244215896753758805169 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G029082F00AtanDown * q11EdgeS005G029082F00AtanH0) + ((q11EdgeS005G029082F00AtanDown * q11EdgeS005G029082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G029082F00AtanUp - q11EdgeS005G029082F00AtanDown)) = q11EdgeS005G029082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c6b1de2ff0e08daa : q11EdgeS005G029082F00AtanShifted.lo = N3.frac (11392298309065065219829286885069940746051005067114431819314781899532765094547565523797421201506995736796032010914189357664715104814693789094915605462113669168840046054431) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G029082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2f7d0288faf7b654 : q11EdgeS005G029082F00AtanShifted.hi = N3.frac (11392298309079223449278787414156838987130271236763937577443654557460228134130553708755244950354613781744929710037124491235553380052967541344122250159512602786400244823009) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G029082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F00AtanShifted_exact : atanS q11EdgeS005G029082F00AtanReduced = q11EdgeS005G029082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G029082F00AtanReduced q11EdgeS005G029082F00AtanRatio q11EdgeS005G029082F00AtanIndex q11EdgeS005G029082F00AtanSeries q11EdgeS005G029082F00AtanShifted
    q11EdgeS005G029082F00AtanIndex_exact q11EdgeS005G029082F00AtanRatio_exact q11EdgeS005G029082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G029082F00AtanSeries.lo = N3.frac (15652011582227750270594757345471219432955486735746942848201988599813318655532894674349490869063742770798780942512055105101526202370378024130589913459188559) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bc4264026f0c82a0
  have hBridge9 : q11EdgeS005G029082F00AtanSeries.hi = N3.frac (15652011582376210066465839324192331661980562778551280260338160241373791264644872266033063348293319799737486929917542854428883659539053244215896753758805169) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_53349576b1d33dd4
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((643501108793284386802 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (15652011582227750270594757345471219432955486735746942848201988599813318655532894674349490869063742770798780942512055105101526202370378024130589913459188559 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (11392298309065065219829286885069940746051005067114431819314781899532765094547565523797421201506995736796032010914189357664715104814693789094915605462113669168840046054431 : Int) * 1000000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G029082F00AtanSeries.lo) = N3.frac (11392298309065065219829286885069940746051005067114431819314781899532765094547565523797421201506995736796032010914189357664715104814693789094915605462113669168840046054431) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((643501108793284386803 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (15652011582376210066465839324192331661980562778551280260338160241373791264644872266033063348293319799737486929917542854428883659539053244215896753758805169 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (11392298309079223449278787414156838987130271236763937577443654557460228134130553708755244950354613781744929710037124491235553380052967541344122250159512602786400244823009 : Int) * 1000000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G029082F00AtanSeries.hi) = N3.frac (11392298309079223449278787414156838987130271236763937577443654557460228134130553708755244950354613781744929710037124491235553380052967541344122250159512602786400244823009) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G029082F00AtanShifted.lo = N3.frac (11392298309065065219829286885069940746051005067114431819314781899532765094547565523797421201506995736796032010914189357664715104814693789094915605462113669168840046054431) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c6b1de2ff0e08daa
  have hBridge21 : q11EdgeS005G029082F00AtanShifted.hi = N3.frac (11392298309079223449278787414156838987130271236763937577443654557460228134130553708755244950354613781744929710037124491235553380052967541344122250159512602786400244823009) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f7d0288faf7b654
  have hInt22 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (11392298309065065219829286885069940746051005067114431819314781899532765094547565523797421201506995736796032010914189357664715104814693789094915605462113669168840046054431 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (11392298309065065219829286885069940746051005067114431819314781899532765094547565523797421201506995736796032010914189357664715104814693789094915605462113669168840046054431 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G029082F00AtanSeries.lo) = q11EdgeS005G029082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt27 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt28 : (11392298309079223449278787414156838987130271236763937577443654557460228134130553708755244950354613781744929710037124491235553380052967541344122250159512602786400244823009 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (11392298309079223449278787414156838987130271236763937577443654557460228134130553708755244950354613781744929710037124491235553380052967541344122250159512602786400244823009 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G029082F00AtanSeries.hi) = q11EdgeS005G029082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G029082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4be27410e436e16b : q11EdgeS005G029082F00AtanPositive.lo = N3.frac (11392298309065065219829286885069940746051005067114431819314781899532765094547565523797421201506995736796032010914189357664715104814693789094915605462113669168840046054431) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G029082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c03dbb2ce28c351f : q11EdgeS005G029082F00AtanPositive.hi = N3.frac (11392298309079223449278787414156838987130271236763937577443654557460228134130553708755244950354613781744929710037124491235553380052967541344122250159512602786400244823009) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G029082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G029082F00AtanPositive_exact : atanP q11EdgeS005G029082F00AtanMagnitude = q11EdgeS005G029082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G029082F00AtanMagnitude q11EdgeS005G029082F00AtanReduced q11EdgeS005G029082F00AtanShifted q11EdgeS005G029082F00AtanPositive
    q11EdgeS005G029082F00AtanReduced_exact q11EdgeS005G029082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082F00AtanMagnitude = N3.frac (330905916487925087) (362016882750000000) := by simp only [q11EdgeS005G029082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (362016882750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (330905916487925087 : Int) * 1 ≤ (1 : Int) * 362016882750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G029082F00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G029082F00AtanShifted.lo = N3.frac (11392298309065065219829286885069940746051005067114431819314781899532765094547565523797421201506995736796032010914189357664715104814693789094915605462113669168840046054431) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c6b1de2ff0e08daa
  have hBridge10 : q11EdgeS005G029082F00AtanShifted.hi = N3.frac (11392298309079223449278787414156838987130271236763937577443654557460228134130553708755244950354613781744929710037124491235553380052967541344122250159512602786400244823009) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f7d0288faf7b654
  have hBridge11 : q11EdgeS005G029082F00AtanPositive.lo = N3.frac (11392298309065065219829286885069940746051005067114431819314781899532765094547565523797421201506995736796032010914189357664715104814693789094915605462113669168840046054431) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4be27410e436e16b
  have hBridge12 : q11EdgeS005G029082F00AtanPositive.hi = N3.frac (11392298309079223449278787414156838987130271236763937577443654557460228134130553708755244950354613781744929710037124491235553380052967541344122250159512602786400244823009) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c03dbb2ce28c351f
  have hInt13 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt14 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt15 : (11392298309065065219829286885069940746051005067114431819314781899532765094547565523797421201506995736796032010914189357664715104814693789094915605462113669168840046054431 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (11392298309065065219829286885069940746051005067114431819314781899532765094547565523797421201506995736796032010914189357664715104814693789094915605462113669168840046054431 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G029082F00AtanShifted.lo = q11EdgeS005G029082F00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt19 : (11392298309079223449278787414156838987130271236763937577443654557460228134130553708755244950354613781744929710037124491235553380052967541344122250159512602786400244823009 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (11392298309079223449278787414156838987130271236763937577443654557460228134130553708755244950354613781744929710037124491235553380052967541344122250159512602786400244823009 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G029082F00AtanShifted.hi = q11EdgeS005G029082F00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G029082F00AtanValue_exact : atanI q11EdgeS005G029082F00AtanArgument = q11EdgeS005G029082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G029082F00AtanArgument q11EdgeS005G029082F00AtanMagnitude q11EdgeS005G029082F00AtanPositive q11EdgeS005G029082F00AtanValue
    q11EdgeS005G029082F00AtanMagnitude_exact q11EdgeS005G029082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082F00AtanArgument = N3.frac (330905916487925087) (362016882750000000) := by simp only [q11EdgeS005G029082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (362016882750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 362016882750000000 ≤ (330905916487925087 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G029082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G029082F00AtanPositive.lo = N3.frac (11392298309065065219829286885069940746051005067114431819314781899532765094547565523797421201506995736796032010914189357664715104814693789094915605462113669168840046054431) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4be27410e436e16b
  have hBridge10 : q11EdgeS005G029082F00AtanPositive.hi = N3.frac (11392298309079223449278787414156838987130271236763937577443654557460228134130553708755244950354613781744929710037124491235553380052967541344122250159512602786400244823009) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c03dbb2ce28c351f
  have hInt11 : 0 < ((36716461181640625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt12 : (814221483507 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) ≤ (11392298309065065219829286885069940746051005067114431819314781899532765094547565523797421201506995736796032010914189357664715104814693789094915605462113669168840046054431 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15069250873925225893389388384548918909775402384050368050292881631268871511167618783232013820614630837499982557426426860522576098231607922949050086075264015082235107475456 rfl
  have hInt13 : (11392298309065065219829286885069940746051005067114431819314781899532765094547565523797421201506995736796032010914189357664715104814693789094915605462113669168840046054431 : Int) * 1099511627776 < ((814221483507 : Int)+1) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 314725982031983822859122763871804644953689263002609781141043865764960417736186192720854655282257596375644559139864977106191525915924747040347901252735984917764892524543 rfl
  have hBridge14 : (rdn q11EdgeS005G029082F00AtanPositive.lo) = N3.frac (814221483507) 1099511627776 := root129_rdn_cert (814221483507 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((36716461181640625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt16 : ((814221483509 : Int)-1) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) < (11392298309079223449278787414156838987130271236763937577443654557460228134130553708755244950354613781744929710037124491235553380052967541344122250159512602786400244823009 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15252411926414443303649597240063412589942954251159110320503473320203099063416361809234266126790986303183851688192510434972496065904614368792032553837446420791542608297983 rfl
  have hInt17 : (11392298309079223449278787414156838987130271236763937577443654557460228134130553708755244950354613781744929710037124491235553380052967541344122250159512602786400244823009 : Int) * 1099511627776 ≤ (814221483509 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 131564929542766412598913908357310964786137395893867510930452176830732865487443166718602349105902130691775428373781402656271558242918301197365433490553579208457391702016 rfl
  have hBridge18 : (rup q11EdgeS005G029082F00AtanPositive.hi) = N3.frac (814221483509) 1099511627776 := root129_rup_cert (814221483509 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G029082F00AtanValue.lo = N3.frac (814221483507) (1099511627776) := by simp only [q11EdgeS005G029082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G029082F00AtanValue.hi = N3.frac (814221483509) (1099511627776) := by simp only [q11EdgeS005G029082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (814221483507 : Int) * 1099511627776 = (814221483507 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G029082F00AtanPositive.lo) = q11EdgeS005G029082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (814221483509 : Int) * 1099511627776 = (814221483509 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G029082F00AtanPositive.hi) = q11EdgeS005G029082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G029082F00 : EV := ⟨⟨((-259911521679 : Rat) / 1099511627776), ((-64977880419 : Rat) / 274877906944)⟩, ⟨((-73773638619 : Rat) / 274877906944), ((-295094554475 : Rat) / 1099511627776)⟩, ⟨((814221483507 : Rat) / 1099511627776), ((814221483509 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G029082F00AtU_exact : edge q11EdgeS005G029082F00U q11EdgeS005G029082Y = q11EdgeS005G029082F00 := by
  refine q11Edge082_exact q11EdgeS005G029082F00U q11EdgeS005G029082Y q11EdgeS005G029082F00LogArgument q11EdgeS005G029082F00AtanArgument q11EdgeS005G029082F00LogValue q11EdgeS005G029082F00AtanValue q11EdgeS005G029082F00
    q11EdgeS005G029082F00LogArgument_exact q11EdgeS005G029082F00AtanArgument_exact q11EdgeS005G029082F00LogValue_exact q11EdgeS005G029082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G029082F00U = N3.frac (992717749463775261) (1924364635402445000) := by simp only [q11EdgeS005G029082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (1924364635402445000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 1924364635402445000 ≤ (992717749463775261 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G029082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (384872927080489 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 384872927080489 ≤ (217210129650000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G029082F00LogValue.lo = N3.frac (-73773638619) (137438953472) := by simp only [q11EdgeS005G029082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G029082F00LogValue.hi = N3.frac (-295094554475) (549755813888) := by simp only [q11EdgeS005G029082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-73773638619 : Int) * (274877906944 : Int) = (-73773638619 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F00LogValue.lo) = N3.frac (-73773638619) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-295094554475 : Int) * (1099511627776 : Int) = (-295094554475 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F00LogValue.hi) = N3.frac (-295094554475) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G029082F00AtanValue.lo = N3.frac (814221483507) (1099511627776) := by simp only [q11EdgeS005G029082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G029082F00AtanValue.hi = N3.frac (814221483509) (1099511627776) := by simp only [q11EdgeS005G029082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-73773638619 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-348651545563 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F00LogValue.lo) - (1 : Rat)) = N3.frac (-348651545563) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (528965323176477764700078080000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (992717749463775261 : Int) * (-348651545563 : Int) * (528965323176477764700078080000 : Int) = (-346112577658368259228533716943 : Int) * 1924364635402445000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F00LogValue.lo) - (1 : Rat))) = N3.frac (-346112577658368259228533716943) (528965323176477764700078080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (217210129650000 : Int) * (814221483507 : Int) * (26448266158823888235003904 : Int) = (11053572124773175417659375 : Int) * 384872927080489 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G029082Y * q11EdgeS005G029082F00AtanValue.lo) = N3.frac (11053572124773175417659375) (26448266158823888235003904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (528965323176477764700078080000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (528965323176477764700078080000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-346112577658368259228533716943 : Int) * 26448266158823888235003904 + (11053572124773175417659375 : Int) * 528965323176477764700078080000) * (528965323176477764700078080000 : Int) = (-125041135162904750875346216943 : Int) * 528965323176477764700078080000 * 26448266158823888235003904 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082F00AtanValue.lo)) = N3.frac (-125041135162904750875346216943) (528965323176477764700078080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-295094554475 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1394606182251 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F00LogValue.hi) - (1 : Rat)) = N3.frac (-1394606182251) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1924364635402445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2115861292705911058800312320000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (992717749463775261 : Int) * (-1394606182251 : Int) * (2115861292705911058800312320000 : Int) = (-1384450310632480319164671092511 : Int) * 1924364635402445000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F00LogValue.hi) - (1 : Rat))) = N3.frac (-1384450310632480319164671092511) (2115861292705911058800312320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (217210129650000 : Int) * (814221483509 : Int) * (26448266158823888235003904 : Int) = (11053572124800326683865625 : Int) * 384872927080489 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G029082Y * q11EdgeS005G029082F00AtanValue.hi) = N3.frac (11053572124800326683865625) (26448266158823888235003904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2115861292705911058800312320000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (26448266158823888235003904 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (2115861292705911058800312320000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-1384450310632480319164671092511 : Int) * 26448266158823888235003904 + (11053572124800326683865625 : Int) * 2115861292705911058800312320000) * (2115861292705911058800312320000 : Int) = (-500164540648454184455421092511 : Int) * 2115861292705911058800312320000 * 26448266158823888235003904 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082F00AtanValue.hi)) = N3.frac (-500164540648454184455421092511) (2115861292705911058800312320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (528965323176477764700078080000 : Nat) := by decide +kernel
  have hInt79 : (-259911521679 : Int) * 528965323176477764700078080000 ≤ (-125041135162904750875346216943 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-125041135162904750875346216943 : Int) * 1099511627776 < ((-259911521679 : Int)+1) * 528965323176477764700078080000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082F00AtanValue.lo))) = N3.frac (-259911521679) 1099511627776 := root129_rdn_cert (-259911521679 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2115861292705911058800312320000 : Nat) := by decide +kernel
  have hInt83 : ((-259911521676 : Int)-1) * 2115861292705911058800312320000 < (-500164540648454184455421092511 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-500164540648454184455421092511 : Int) * 1099511627776 ≤ (-259911521676 : Int) * 2115861292705911058800312320000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082F00AtanValue.hi))) = N3.frac (-259911521676) 1099511627776 := root129_rup_cert (-259911521676 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G029082F00.g.lo = N3.frac (-259911521679) (1099511627776) := by simp only [q11EdgeS005G029082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-259911521679 : Int) * 1099511627776 = (-259911521679 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082F00AtanValue.lo))) = q11EdgeS005G029082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G029082F00.g.hi = N3.frac (-64977880419) (274877906944) := by simp only [q11EdgeS005G029082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-259911521676 : Int) * 274877906944 = (-64977880419 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G029082Y * q11EdgeS005G029082F00AtanValue.hi))) = q11EdgeS005G029082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G029082F00.l.lo = N3.frac (-73773638619) (274877906944) := by simp only [q11EdgeS005G029082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-73773638619 : Int) * 274877906944 = (-73773638619 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F00LogValue.lo) = q11EdgeS005G029082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G029082F00.l.hi = N3.frac (-295094554475) (1099511627776) := by simp only [q11EdgeS005G029082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-295094554475 : Int) * 1099511627776 = (-295094554475 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G029082F00LogValue.hi) = q11EdgeS005G029082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G029082F00.a.lo = N3.frac (814221483507) (1099511627776) := by simp only [q11EdgeS005G029082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (814221483507 : Int) * 1099511627776 = (814221483507 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G029082F00AtanValue.lo = q11EdgeS005G029082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G029082F00.a.hi = N3.frac (814221483509) (1099511627776) := by simp only [q11EdgeS005G029082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (814221483509 : Int) * 1099511627776 = (814221483509 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G029082F00AtanValue.hi = q11EdgeS005G029082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G029082F00_exact : edge (q11EdgeS005G029082X + frequencyEdge 0) q11EdgeS005G029082Y = q11EdgeS005G029082F00 := by
  rw [q11EdgeS005G029082F00U_exact]
  exact q11EdgeS005G029082F00AtU_exact

end Li2Lean.P0.Q11Data
end
