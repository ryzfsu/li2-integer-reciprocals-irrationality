/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G031.Coordinates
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

def q11EdgeS005G031082P03U : Rat := ((-75758715365090382441 : Rat) / 113831416154012361250)
def q11EdgeS005G031082P03LogArgument : Rat := ((8529116217548108862292286519978141118481 : Rat) / 12957591303627946348901867417800501562500)
def q11EdgeS005G031082P03AtanArgument : Rat := ((-75758715365090382441 : Rat) / 52817925591406250000)
theorem q11EdgeS005G031082P03U_exact : q11EdgeS005G031082X - pinnedEdge 3 = q11EdgeS005G031082P03U := by
  have hBridge1 : q11EdgeS005G031082X = N3.frac (-18456321075330626639) (455325664616049445000) := by simp only [q11EdgeS005G031082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (113831416154012361250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-18456321075330626639 : Int) * 32 - (20 : Int) * 455325664616049445000) * (113831416154012361250 : Int) = (-75758715365090382441 : Int) * 455325664616049445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G031082X - pinnedEdge 3) = N3.frac (-75758715365090382441) (113831416154012361250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G031082P03U = N3.frac (-75758715365090382441) (113831416154012361250) := by simp only [q11EdgeS005G031082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (113831416154012361250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (113831416154012361250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-75758715365090382441 : Int) * 113831416154012361250 = (-75758715365090382441 : Int) * 113831416154012361250 := by decide +kernel
  have hBridge12 : (q11EdgeS005G031082X - pinnedEdge 3) = q11EdgeS005G031082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G031082P03LogArgument_exact : q11EdgeS005G031082P03U ^ 2 + q11EdgeS005G031082Y ^ 2 = q11EdgeS005G031082P03LogArgument := by
  have hBridge1 : q11EdgeS005G031082P03U = N3.frac (-75758715365090382441) (113831416154012361250) := by simp only [q11EdgeS005G031082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (113831416154012361250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (113831416154012361250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (12957591303627946348901867417800501562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-75758715365090382441 : Int) * (-75758715365090382441 : Int) * (12957591303627946348901867417800501562500 : Int) = (5739382953768781598468433980915641118481 : Int) * 113831416154012361250 * 113831416154012361250 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P03U * q11EdgeS005G031082P03U) = N3.frac (5739382953768781598468433980915641118481) (12957591303627946348901867417800501562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P03U ^ 2) = (q11EdgeS005G031082P03U * q11EdgeS005G031082P03U) := pow_two q11EdgeS005G031082P03U
  have hBridge8 : (q11EdgeS005G031082P03U ^ 2) = N3.frac (5739382953768781598468433980915641118481) (12957591303627946348901867417800501562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082Y = N3.frac (42254340473125000) (91065132923209889) := by simp only [q11EdgeS005G031082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8292858434321885663297195147392321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (42254340473125000 : Int) * (42254340473125000 : Int) * (8292858434321885663297195147392321 : Int) = (1785429288818769448847265625000000 : Int) * 91065132923209889 * 91065132923209889 := by decide +kernel
  have hBridge14 : (q11EdgeS005G031082Y * q11EdgeS005G031082Y) = N3.frac (1785429288818769448847265625000000) (8292858434321885663297195147392321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G031082Y ^ 2) = (q11EdgeS005G031082Y * q11EdgeS005G031082Y) := pow_two q11EdgeS005G031082Y
  have hBridge16 : (q11EdgeS005G031082Y ^ 2) = N3.frac (1785429288818769448847265625000000) (8292858434321885663297195147392321) := hBridge15.trans hBridge14
  have hInt17 : (12957591303627946348901867417800501562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8292858434321885663297195147392321 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (12957591303627946348901867417800501562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((5739382953768781598468433980915641118481 : Int) * 8292858434321885663297195147392321 + (1785429288818769448847265625000000 : Int) * 12957591303627946348901867417800501562500) * (12957591303627946348901867417800501562500 : Int) = (8529116217548108862292286519978141118481 : Int) * 12957591303627946348901867417800501562500 * 8292858434321885663297195147392321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G031082P03U ^ 2) + (q11EdgeS005G031082Y ^ 2)) = N3.frac (8529116217548108862292286519978141118481) (12957591303627946348901867417800501562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G031082P03LogArgument = N3.frac (8529116217548108862292286519978141118481) (12957591303627946348901867417800501562500) := by simp only [q11EdgeS005G031082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (12957591303627946348901867417800501562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (12957591303627946348901867417800501562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8529116217548108862292286519978141118481 : Int) * 12957591303627946348901867417800501562500 = (8529116217548108862292286519978141118481 : Int) * 12957591303627946348901867417800501562500 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G031082P03U ^ 2) + (q11EdgeS005G031082Y ^ 2)) = q11EdgeS005G031082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G031082P03AtanArgument_exact : q11EdgeS005G031082P03U / q11EdgeS005G031082Y = q11EdgeS005G031082P03AtanArgument := by
  have hBridge1 : q11EdgeS005G031082P03U = N3.frac (-75758715365090382441) (113831416154012361250) := by simp only [q11EdgeS005G031082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082Y = N3.frac (42254340473125000) (91065132923209889) := by simp only [q11EdgeS005G031082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (113831416154012361250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (52817925591406250000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (42254340473125000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-75758715365090382441 : Int) * 91065132923209889 * (52817925591406250000 : Int) = (-75758715365090382441 : Int) * 113831416154012361250 * (42254340473125000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P03U / q11EdgeS005G031082Y) = N3.frac (-75758715365090382441) (52817925591406250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G031082P03AtanArgument = N3.frac (-75758715365090382441) (52817925591406250000) := by simp only [q11EdgeS005G031082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (52817925591406250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (52817925591406250000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-75758715365090382441 : Int) * 52817925591406250000 = (-75758715365090382441 : Int) * 52817925591406250000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G031082P03U / q11EdgeS005G031082Y) = q11EdgeS005G031082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G031082P03LogK : Int := -1
def q11EdgeS005G031082P03LogDown : Rat := ((90466876097 : Rat) / 68719476736)
def q11EdgeS005G031082P03LogUp : Rat := ((1447470017553 : Rat) / 1099511627776)
def q11EdgeS005G031082P03LogY : Rat := ((21747399361 : Rat) / 159186352833)
theorem q11EdgeS005G031082P03LogK_exact : logRed q11EdgeS005G031082P03LogArgument = q11EdgeS005G031082P03LogK := by
  have hBridge1 : q11EdgeS005G031082P03LogArgument = N3.frac (8529116217548108862292286519978141118481) (12957591303627946348901867417800501562500) := by simp only [q11EdgeS005G031082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (12957591303627946348901867417800501562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (2615596588015093560009655992392601434921 : Int) * 8529116217548108862292286519978141118481 + (-1721672396871855258105477122834660992942 : Int) * 12957591303627946348901867417800501562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G031082P03LogArgument.num = (8529116217548108862292286519978141118481 : Int) ∧ q11EdgeS005G031082P03LogArgument.den = (12957591303627946348901867417800501562500 : Nat) := N3.canonical hInt2 (2615596588015093560009655992392601434921) (-1721672396871855258105477122834660992942) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 8529116217548108862292286519978141118481 := by decide +kernel
  have hInt6 : (8529116217548108862292286519978141118481 : Nat) < 2 ^ (132 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 8529116217548108862292286519978141118481 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 133 ≤ 12957591303627946348901867417800501562500 := by decide +kernel
  have hInt9 : (12957591303627946348901867417800501562500 : Nat) < 2 ^ (133 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 12957591303627946348901867417800501562500 = 133 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (12957591303627946348901867417800501562500 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6478795651813973174450933708900250781250 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8529116217548108862292286519978141118481 : Int) * 2 * (6478795651813973174450933708900250781250 : Int) = (8529116217548108862292286519978141118481 : Int) * 12957591303627946348901867417800501562500 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G031082P03LogArgument / pow2z (-1 : Int)) = N3.frac (8529116217548108862292286519978141118481) (6478795651813973174450933708900250781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (6478795651813973174450933708900250781250 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (8529116217548108862292286519978141118481 : Int) * 3 ≤ (4 : Int) * 6478795651813973174450933708900250781250 := by decide +kernel
  have hBridge43 : (q11EdgeS005G031082P03LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (6478795651813973174450933708900250781250 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 6478795651813973174450933708900250781250 ≤ (8529116217548108862292286519978141118481 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G031082P03LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (132 : Int) - 133 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G031082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G031082P03LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 8529116217548108862292286519978141118481 : Int) - (Nat.log2 12957591303627946348901867417800501562500 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G031082P03LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS005G031082P03LogDown_exact : rdn (q11EdgeS005G031082P03LogArgument / pow2z q11EdgeS005G031082P03LogK) = q11EdgeS005G031082P03LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G031082P03LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G031082P03LogK]
  have hBridge9 : pow2z q11EdgeS005G031082P03LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G031082P03LogArgument = N3.frac (8529116217548108862292286519978141118481) (12957591303627946348901867417800501562500) := by simp only [q11EdgeS005G031082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (12957591303627946348901867417800501562500 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6478795651813973174450933708900250781250 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (8529116217548108862292286519978141118481 : Int) * 2 * (6478795651813973174450933708900250781250 : Int) = (8529116217548108862292286519978141118481 : Int) * 12957591303627946348901867417800501562500 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G031082P03LogArgument / pow2z q11EdgeS005G031082P03LogK) = N3.frac (8529116217548108862292286519978141118481) (6478795651813973174450933708900250781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6478795651813973174450933708900250781250 : Nat) := by decide +kernel
  have hInt18 : (1447470017552 : Int) * 6478795651813973174450933708900250781250 ≤ (8529116217548108862292286519978141118481 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (8529116217548108862292286519978141118481 : Int) * 1099511627776 < ((1447470017552 : Int)+1) * 6478795651813973174450933708900250781250 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G031082P03LogArgument / pow2z q11EdgeS005G031082P03LogK)) = N3.frac (1447470017552) 1099511627776 := root129_rdn_cert (1447470017552 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G031082P03LogDown = N3.frac (90466876097) (68719476736) := by simp only [q11EdgeS005G031082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1447470017552 : Int) * 68719476736 = (90466876097 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G031082P03LogArgument / pow2z q11EdgeS005G031082P03LogK)) = q11EdgeS005G031082P03LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G031082P03LogUp_exact : rup (q11EdgeS005G031082P03LogArgument / pow2z q11EdgeS005G031082P03LogK) = q11EdgeS005G031082P03LogUp := by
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
  have hBridge15 : pow2z q11EdgeS005G031082P03LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G031082P03LogK]
  have hBridge16 : pow2z q11EdgeS005G031082P03LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G031082P03LogArgument = N3.frac (8529116217548108862292286519978141118481) (12957591303627946348901867417800501562500) := by simp only [q11EdgeS005G031082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (12957591303627946348901867417800501562500 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6478795651813973174450933708900250781250 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8529116217548108862292286519978141118481 : Int) * 2 * (6478795651813973174450933708900250781250 : Int) = (8529116217548108862292286519978141118481 : Int) * 12957591303627946348901867417800501562500 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G031082P03LogArgument / pow2z q11EdgeS005G031082P03LogK) = N3.frac (8529116217548108862292286519978141118481) (6478795651813973174450933708900250781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6478795651813973174450933708900250781250 : Nat) := by decide +kernel
  have hInt25 : ((1447470017553 : Int)-1) * 6478795651813973174450933708900250781250 < (8529116217548108862292286519978141118481 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (8529116217548108862292286519978141118481 : Int) * 1099511627776 ≤ (1447470017553 : Int) * 6478795651813973174450933708900250781250 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G031082P03LogArgument / pow2z q11EdgeS005G031082P03LogK)) = N3.frac (1447470017553) 1099511627776 := root129_rup_cert (1447470017553 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G031082P03LogUp = N3.frac (1447470017553) (1099511627776) := by simp only [q11EdgeS005G031082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1447470017553 : Int) * 1099511627776 = (1447470017553 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G031082P03LogArgument / pow2z q11EdgeS005G031082P03LogK)) = q11EdgeS005G031082P03LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G031082P03LogY_exact : logCoordinate q11EdgeS005G031082P03LogDown = q11EdgeS005G031082P03LogY := by
  have hBridge1 : q11EdgeS005G031082P03LogDown = N3.frac (90466876097) (68719476736) := by simp only [q11EdgeS005G031082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((90466876097 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (21747399361 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G031082P03LogDown - (1 : Rat)) = N3.frac (21747399361) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((90466876097 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (159186352833 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G031082P03LogDown + (1 : Rat)) = N3.frac (159186352833) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (159186352833 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (159186352833 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21747399361 : Int) * 68719476736 * (159186352833 : Int) = (21747399361 : Int) * 68719476736 * (159186352833 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G031082P03LogDown - (1 : Rat)) / (q11EdgeS005G031082P03LogDown + (1 : Rat))) = N3.frac (21747399361) (159186352833) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G031082P03LogDown = ((q11EdgeS005G031082P03LogDown - (1 : Rat)) / (q11EdgeS005G031082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G031082P03LogDown = N3.frac (21747399361) (159186352833) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G031082P03LogY = N3.frac (21747399361) (159186352833) := by simp only [q11EdgeS005G031082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (159186352833 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (159186352833 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (21747399361 : Int) * 159186352833 = (21747399361 : Int) * 159186352833 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G031082P03LogDown = q11EdgeS005G031082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G031082P03LogH0 : Rat := ((4048023646977065755690351169195701627575427708459046309410513035004795619886276725760389442670052961187428680358668 : Rat) / 4022713060558659765815205956119617693946226939544110548176323494115336764106894248743396727433679411922840195652865)
def q11EdgeS005G031082P03LogH1 : Rat := ((53516480925924833520540045593775157255133237348758168267090911874113612894677448820114588043 : Rat) / 158747681190974894408209109522787892046975988575467573468576201717180886687594806047506470785)
def q11EdgeS005G031082P03LogH2 : Rat := ((1269876274944848037184177174677781737864492926213578230979067011208288 : Rat) / 6264634316227269048490400723023622490801349246545544019322997053592065)
def q11EdgeS005G031082P03LogH3 : Rat := ((7167537353118379696266110455809461971160785975 : Rat) / 49444052122990621387176432641960175646801104717)
def q11EdgeS005G031082P03LogH4 : Rat := ((31444420957966383028852 : Rat) / 278743244210996038384779)
def q11EdgeS005G031082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G031082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G031082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G031082P03LogP1 : Rat := ((472949378966823208321 : Rat) / 25340294928272367125889)
def q11EdgeS005G031082P03LogP2 : Rat := ((223681115065103754957509864824111763639041 : Rat) / 642130547051826251781512112233249034374040321)
def q11EdgeS005G031082P03LogP3 : Rat := ((105789844456647343720681086154191634557822215147073249791660161 : Rat) / 16271777444746153372702339540321097378704803237780633816423368970369)
def q11EdgeS005G031082P03LogP4 : Rat := ((50033241236768186003403667284280686651783889113843322244624784969098579686939399681 : Rat) / 412331639457077647813530154604643875446690879416798892126171952512158147240505989733783041)
def q11EdgeS005G031082P03LogP5 : Rat := ((23663190370626763115728845906173520159219571586187749456033762321988524284280049459073378598686143945601 : Rat) / 10448605352100414976143392093817188815444745297517170255003437647052822763914011035697134356970595875124260248449)
def q11EdgeS005G031082P03LogP6 : Rat := ((11191491190161638718977259883158841736666666647985006444904177135733392903229456262549848548281007876833295590991988514545921 : Rat) / 264770741211349656375961652572047398105365000891574522135748477500160466366235753403583893060207188765830570694915528081279307199996161)
theorem q11EdgeS005G031082P03LogH6_exact : hsum (q11EdgeS005G031082P03LogY ^ 2) 6 0 = q11EdgeS005G031082P03LogH6 := by
  have hBridge1 : q11EdgeS005G031082P03LogY = N3.frac (21747399361) (159186352833) := by simp only [q11EdgeS005G031082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (159186352833 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (159186352833 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (25340294928272367125889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (21747399361 : Int) * (21747399361 : Int) * (25340294928272367125889 : Int) = (472949378966823208321 : Int) * 159186352833 * 159186352833 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogY) = N3.frac (472949378966823208321) (25340294928272367125889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P03LogY ^ 2) = (q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogY) := pow_two q11EdgeS005G031082P03LogY
  have hBridge8 : (q11EdgeS005G031082P03LogY ^ 2) = N3.frac (472949378966823208321) (25340294928272367125889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G031082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G031082P03LogH5_exact : hsum (q11EdgeS005G031082P03LogY ^ 2) 5 1 = q11EdgeS005G031082P03LogH5 := by
  have hBridge1 : q11EdgeS005G031082P03LogY = N3.frac (21747399361) (159186352833) := by simp only [q11EdgeS005G031082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (159186352833 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (159186352833 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (25340294928272367125889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (21747399361 : Int) * (21747399361 : Int) * (25340294928272367125889 : Int) = (472949378966823208321 : Int) * 159186352833 * 159186352833 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogY) = N3.frac (472949378966823208321) (25340294928272367125889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P03LogY ^ 2) = (q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogY) := pow_two q11EdgeS005G031082P03LogY
  have hBridge8 : (q11EdgeS005G031082P03LogY ^ 2) = N3.frac (472949378966823208321) (25340294928272367125889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (25340294928272367125889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (472949378966823208321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 25340294928272367125889 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P03LogY ^ 2) * q11EdgeS005G031082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G031082P03LogY ^ 2) * q11EdgeS005G031082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G031082P03LogY ^ 2) * q11EdgeS005G031082P03LogH6)) = q11EdgeS005G031082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P03LogY ^ 2) 5 0 q11EdgeS005G031082P03LogH6 q11EdgeS005G031082P03LogH5 q11EdgeS005G031082P03LogH6_exact hBridge32
theorem q11EdgeS005G031082P03LogH4_exact : hsum (q11EdgeS005G031082P03LogY ^ 2) 4 2 = q11EdgeS005G031082P03LogH4 := by
  have hBridge1 : q11EdgeS005G031082P03LogY = N3.frac (21747399361) (159186352833) := by simp only [q11EdgeS005G031082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (159186352833 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (159186352833 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (25340294928272367125889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (21747399361 : Int) * (21747399361 : Int) * (25340294928272367125889 : Int) = (472949378966823208321 : Int) * 159186352833 * 159186352833 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogY) = N3.frac (472949378966823208321) (25340294928272367125889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P03LogY ^ 2) = (q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogY) := pow_two q11EdgeS005G031082P03LogY
  have hBridge8 : (q11EdgeS005G031082P03LogY ^ 2) = N3.frac (472949378966823208321) (25340294928272367125889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P03LogH4 = N3.frac (31444420957966383028852) (278743244210996038384779) := by simp only [q11EdgeS005G031082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (25340294928272367125889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (278743244210996038384779 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (472949378966823208321 : Int) * (1 : Int) * (278743244210996038384779 : Int) = (472949378966823208321 : Int) * 25340294928272367125889 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P03LogY ^ 2) * q11EdgeS005G031082P03LogH5) = N3.frac (472949378966823208321) (278743244210996038384779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (278743244210996038384779 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (278743244210996038384779 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 278743244210996038384779 + (472949378966823208321 : Int) * 9) * (278743244210996038384779 : Int) = (31444420957966383028852 : Int) * 9 * 278743244210996038384779 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G031082P03LogY ^ 2) * q11EdgeS005G031082P03LogH5)) = N3.frac (31444420957966383028852) (278743244210996038384779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (278743244210996038384779 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (278743244210996038384779 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (31444420957966383028852 : Int) * 278743244210996038384779 = (31444420957966383028852 : Int) * 278743244210996038384779 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G031082P03LogY ^ 2) * q11EdgeS005G031082P03LogH5)) = q11EdgeS005G031082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P03LogY ^ 2) 4 1 q11EdgeS005G031082P03LogH5 q11EdgeS005G031082P03LogH4 q11EdgeS005G031082P03LogH5_exact hBridge32
theorem q11EdgeS005G031082P03LogH3_exact : hsum (q11EdgeS005G031082P03LogY ^ 2) 3 3 = q11EdgeS005G031082P03LogH3 := by
  have hBridge1 : q11EdgeS005G031082P03LogY = N3.frac (21747399361) (159186352833) := by simp only [q11EdgeS005G031082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (159186352833 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (159186352833 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (25340294928272367125889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (21747399361 : Int) * (21747399361 : Int) * (25340294928272367125889 : Int) = (472949378966823208321 : Int) * 159186352833 * 159186352833 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogY) = N3.frac (472949378966823208321) (25340294928272367125889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P03LogY ^ 2) = (q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogY) := pow_two q11EdgeS005G031082P03LogY
  have hBridge8 : (q11EdgeS005G031082P03LogY ^ 2) = N3.frac (472949378966823208321) (25340294928272367125889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P03LogH3 = N3.frac (7167537353118379696266110455809461971160785975) (49444052122990621387176432641960175646801104717) := by simp only [q11EdgeS005G031082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P03LogH4 = N3.frac (31444420957966383028852) (278743244210996038384779) := by simp only [q11EdgeS005G031082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (25340294928272367125889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (278743244210996038384779 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7063436017570088769596633234565739378114443531 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (472949378966823208321 : Int) * (31444420957966383028852 : Int) * (7063436017570088769596633234565739378114443531 : Int) = (14871619364041560952782460177674656149477492 : Int) * 25340294928272367125889 * 278743244210996038384779 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P03LogY ^ 2) * q11EdgeS005G031082P03LogH4) = N3.frac (14871619364041560952782460177674656149477492) (7063436017570088769596633234565739378114443531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7063436017570088769596633234565739378114443531 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (49444052122990621387176432641960175646801104717 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7063436017570088769596633234565739378114443531 + (14871619364041560952782460177674656149477492 : Int) * 7) * (49444052122990621387176432641960175646801104717 : Int) = (7167537353118379696266110455809461971160785975 : Int) * 7 * 7063436017570088769596633234565739378114443531 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G031082P03LogY ^ 2) * q11EdgeS005G031082P03LogH4)) = N3.frac (7167537353118379696266110455809461971160785975) (49444052122990621387176432641960175646801104717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49444052122990621387176432641960175646801104717 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (49444052122990621387176432641960175646801104717 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7167537353118379696266110455809461971160785975 : Int) * 49444052122990621387176432641960175646801104717 = (7167537353118379696266110455809461971160785975 : Int) * 49444052122990621387176432641960175646801104717 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G031082P03LogY ^ 2) * q11EdgeS005G031082P03LogH4)) = q11EdgeS005G031082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P03LogY ^ 2) 3 2 q11EdgeS005G031082P03LogH4 q11EdgeS005G031082P03LogH3 q11EdgeS005G031082P03LogH4_exact hBridge32
theorem q11EdgeS005G031082P03LogH2_exact : hsum (q11EdgeS005G031082P03LogY ^ 2) 2 4 = q11EdgeS005G031082P03LogH2 := by
  have hBridge1 : q11EdgeS005G031082P03LogY = N3.frac (21747399361) (159186352833) := by simp only [q11EdgeS005G031082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (159186352833 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (159186352833 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (25340294928272367125889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (21747399361 : Int) * (21747399361 : Int) * (25340294928272367125889 : Int) = (472949378966823208321 : Int) * 159186352833 * 159186352833 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogY) = N3.frac (472949378966823208321) (25340294928272367125889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P03LogY ^ 2) = (q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogY) := pow_two q11EdgeS005G031082P03LogY
  have hBridge8 : (q11EdgeS005G031082P03LogY ^ 2) = N3.frac (472949378966823208321) (25340294928272367125889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P03LogH2 = N3.frac (1269876274944848037184177174677781737864492926213578230979067011208288) (6264634316227269048490400723023622490801349246545544019322997053592065) := by simp only [q11EdgeS005G031082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P03LogH3 = N3.frac (7167537353118379696266110455809461971160785975) (49444052122990621387176432641960175646801104717) := by simp only [q11EdgeS005G031082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (25340294928272367125889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (49444052122990621387176432641960175646801104717 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1252926863245453809698080144604724498160269849309108803864599410718413 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (472949378966823208321 : Int) * (7167537353118379696266110455809461971160785975 : Int) * (1252926863245453809698080144604724498160269849309108803864599410718413 : Int) = (3389882339878845497219406014611447940844615380893885422893520097975 : Int) * 25340294928272367125889 * 49444052122990621387176432641960175646801104717 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P03LogY ^ 2) * q11EdgeS005G031082P03LogH3) = N3.frac (3389882339878845497219406014611447940844615380893885422893520097975) (1252926863245453809698080144604724498160269849309108803864599410718413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1252926863245453809698080144604724498160269849309108803864599410718413 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6264634316227269048490400723023622490801349246545544019322997053592065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1252926863245453809698080144604724498160269849309108803864599410718413 + (3389882339878845497219406014611447940844615380893885422893520097975 : Int) * 5) * (6264634316227269048490400723023622490801349246545544019322997053592065 : Int) = (1269876274944848037184177174677781737864492926213578230979067011208288 : Int) * 5 * 1252926863245453809698080144604724498160269849309108803864599410718413 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G031082P03LogY ^ 2) * q11EdgeS005G031082P03LogH3)) = N3.frac (1269876274944848037184177174677781737864492926213578230979067011208288) (6264634316227269048490400723023622490801349246545544019322997053592065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6264634316227269048490400723023622490801349246545544019322997053592065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6264634316227269048490400723023622490801349246545544019322997053592065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1269876274944848037184177174677781737864492926213578230979067011208288 : Int) * 6264634316227269048490400723023622490801349246545544019322997053592065 = (1269876274944848037184177174677781737864492926213578230979067011208288 : Int) * 6264634316227269048490400723023622490801349246545544019322997053592065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G031082P03LogY ^ 2) * q11EdgeS005G031082P03LogH3)) = q11EdgeS005G031082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P03LogY ^ 2) 2 3 q11EdgeS005G031082P03LogH3 q11EdgeS005G031082P03LogH2 q11EdgeS005G031082P03LogH3_exact hBridge32
theorem q11EdgeS005G031082P03LogH1_exact : hsum (q11EdgeS005G031082P03LogY ^ 2) 1 5 = q11EdgeS005G031082P03LogH1 := by
  have hBridge1 : q11EdgeS005G031082P03LogY = N3.frac (21747399361) (159186352833) := by simp only [q11EdgeS005G031082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (159186352833 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (159186352833 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (25340294928272367125889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (21747399361 : Int) * (21747399361 : Int) * (25340294928272367125889 : Int) = (472949378966823208321 : Int) * 159186352833 * 159186352833 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogY) = N3.frac (472949378966823208321) (25340294928272367125889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P03LogY ^ 2) = (q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogY) := pow_two q11EdgeS005G031082P03LogY
  have hBridge8 : (q11EdgeS005G031082P03LogY ^ 2) = N3.frac (472949378966823208321) (25340294928272367125889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P03LogH1 = N3.frac (53516480925924833520540045593775157255133237348758168267090911874113612894677448820114588043) (158747681190974894408209109522787892046975988575467573468576201717180886687594806047506470785) := by simp only [q11EdgeS005G031082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P03LogH2 = N3.frac (1269876274944848037184177174677781737864492926213578230979067011208288) (6264634316227269048490400723023622490801349246545544019322997053592065) := by simp only [q11EdgeS005G031082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (25340294928272367125889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6264634316227269048490400723023622490801349246545544019322997053592065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (158747681190974894408209109522787892046975988575467573468576201717180886687594806047506470785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (472949378966823208321 : Int) * (1269876274944848037184177174677781737864492926213578230979067011208288 : Int) * (158747681190974894408209109522787892046975988575467573468576201717180886687594806047506470785 : Int) = (600587195599868717803675752845859906141241156935643777565511301719983998812513470945764448 : Int) * 25340294928272367125889 * 6264634316227269048490400723023622490801349246545544019322997053592065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P03LogY ^ 2) * q11EdgeS005G031082P03LogH2) = N3.frac (600587195599868717803675752845859906141241156935643777565511301719983998812513470945764448) (158747681190974894408209109522787892046975988575467573468576201717180886687594806047506470785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (158747681190974894408209109522787892046975988575467573468576201717180886687594806047506470785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (158747681190974894408209109522787892046975988575467573468576201717180886687594806047506470785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 158747681190974894408209109522787892046975988575467573468576201717180886687594806047506470785 + (600587195599868717803675752845859906141241156935643777565511301719983998812513470945764448 : Int) * 3) * (158747681190974894408209109522787892046975988575467573468576201717180886687594806047506470785 : Int) = (53516480925924833520540045593775157255133237348758168267090911874113612894677448820114588043 : Int) * 3 * 158747681190974894408209109522787892046975988575467573468576201717180886687594806047506470785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G031082P03LogY ^ 2) * q11EdgeS005G031082P03LogH2)) = N3.frac (53516480925924833520540045593775157255133237348758168267090911874113612894677448820114588043) (158747681190974894408209109522787892046975988575467573468576201717180886687594806047506470785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (158747681190974894408209109522787892046975988575467573468576201717180886687594806047506470785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (158747681190974894408209109522787892046975988575467573468576201717180886687594806047506470785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (53516480925924833520540045593775157255133237348758168267090911874113612894677448820114588043 : Int) * 158747681190974894408209109522787892046975988575467573468576201717180886687594806047506470785 = (53516480925924833520540045593775157255133237348758168267090911874113612894677448820114588043 : Int) * 158747681190974894408209109522787892046975988575467573468576201717180886687594806047506470785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G031082P03LogY ^ 2) * q11EdgeS005G031082P03LogH2)) = q11EdgeS005G031082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P03LogY ^ 2) 1 4 q11EdgeS005G031082P03LogH2 q11EdgeS005G031082P03LogH1 q11EdgeS005G031082P03LogH2_exact hBridge32
theorem q11EdgeS005G031082P03LogH0_exact : hsum (q11EdgeS005G031082P03LogY ^ 2) 0 6 = q11EdgeS005G031082P03LogH0 := by
  have hBridge1 : q11EdgeS005G031082P03LogY = N3.frac (21747399361) (159186352833) := by simp only [q11EdgeS005G031082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (159186352833 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (159186352833 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (25340294928272367125889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (21747399361 : Int) * (21747399361 : Int) * (25340294928272367125889 : Int) = (472949378966823208321 : Int) * 159186352833 * 159186352833 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogY) = N3.frac (472949378966823208321) (25340294928272367125889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P03LogY ^ 2) = (q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogY) := pow_two q11EdgeS005G031082P03LogY
  have hBridge8 : (q11EdgeS005G031082P03LogY ^ 2) = N3.frac (472949378966823208321) (25340294928272367125889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P03LogH0 = N3.frac (4048023646977065755690351169195701627575427708459046309410513035004795619886276725760389442670052961187428680358668) (4022713060558659765815205956119617693946226939544110548176323494115336764106894248743396727433679411922840195652865) := by simp only [q11EdgeS005G031082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P03LogH1 = N3.frac (53516480925924833520540045593775157255133237348758168267090911874113612894677448820114588043) (158747681190974894408209109522787892046975988575467573468576201717180886687594806047506470785) := by simp only [q11EdgeS005G031082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (25340294928272367125889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (158747681190974894408209109522787892046975988575467573468576201717180886687594806047506470785 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4022713060558659765815205956119617693946226939544110548176323494115336764106894248743396727433679411922840195652865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (472949378966823208321 : Int) * (53516480925924833520540045593775157255133237348758168267090911874113612894677448820114588043 : Int) * (4022713060558659765815205956119617693946226939544110548176323494115336764106894248743396727433679411922840195652865 : Int) = (25310586418405989875145213076083933629200768914935761234189540889458855779382477016992715236373549264588484705803 : Int) * 25340294928272367125889 * 158747681190974894408209109522787892046975988575467573468576201717180886687594806047506470785 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P03LogY ^ 2) * q11EdgeS005G031082P03LogH1) = N3.frac (25310586418405989875145213076083933629200768914935761234189540889458855779382477016992715236373549264588484705803) (4022713060558659765815205956119617693946226939544110548176323494115336764106894248743396727433679411922840195652865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4022713060558659765815205956119617693946226939544110548176323494115336764106894248743396727433679411922840195652865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4022713060558659765815205956119617693946226939544110548176323494115336764106894248743396727433679411922840195652865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4022713060558659765815205956119617693946226939544110548176323494115336764106894248743396727433679411922840195652865 + (25310586418405989875145213076083933629200768914935761234189540889458855779382477016992715236373549264588484705803 : Int) * 1) * (4022713060558659765815205956119617693946226939544110548176323494115336764106894248743396727433679411922840195652865 : Int) = (4048023646977065755690351169195701627575427708459046309410513035004795619886276725760389442670052961187428680358668 : Int) * 1 * 4022713060558659765815205956119617693946226939544110548176323494115336764106894248743396727433679411922840195652865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G031082P03LogY ^ 2) * q11EdgeS005G031082P03LogH1)) = N3.frac (4048023646977065755690351169195701627575427708459046309410513035004795619886276725760389442670052961187428680358668) (4022713060558659765815205956119617693946226939544110548176323494115336764106894248743396727433679411922840195652865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4022713060558659765815205956119617693946226939544110548176323494115336764106894248743396727433679411922840195652865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4022713060558659765815205956119617693946226939544110548176323494115336764106894248743396727433679411922840195652865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4048023646977065755690351169195701627575427708459046309410513035004795619886276725760389442670052961187428680358668 : Int) * 4022713060558659765815205956119617693946226939544110548176323494115336764106894248743396727433679411922840195652865 = (4048023646977065755690351169195701627575427708459046309410513035004795619886276725760389442670052961187428680358668 : Int) * 4022713060558659765815205956119617693946226939544110548176323494115336764106894248743396727433679411922840195652865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G031082P03LogY ^ 2) * q11EdgeS005G031082P03LogH1)) = q11EdgeS005G031082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P03LogY ^ 2) 0 5 q11EdgeS005G031082P03LogH1 q11EdgeS005G031082P03LogH0 q11EdgeS005G031082P03LogH1_exact hBridge32
theorem q11EdgeS005G031082P03LogP0_exact : (q11EdgeS005G031082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G031082P03LogP0 := by
  have hBridge1 : q11EdgeS005G031082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G031082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G031082P03LogP1_exact : (q11EdgeS005G031082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G031082P03LogP1 := by
  have hBridge1 : q11EdgeS005G031082P03LogP1 = N3.frac (472949378966823208321) (25340294928272367125889) := by simp only [q11EdgeS005G031082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P03LogY = N3.frac (21747399361) (159186352833) := by simp only [q11EdgeS005G031082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (159186352833 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (159186352833 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (25340294928272367125889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (21747399361 : Int) * (21747399361 : Int) * (25340294928272367125889 : Int) = (472949378966823208321 : Int) * 159186352833 * 159186352833 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogY) = N3.frac (472949378966823208321) (25340294928272367125889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P03LogY ^ 2) = (q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogY) := pow_two q11EdgeS005G031082P03LogY
  have hBridge10 : (q11EdgeS005G031082P03LogY ^ 2) = N3.frac (472949378966823208321) (25340294928272367125889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (25340294928272367125889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (25340294928272367125889 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (472949378966823208321 : Int) * (25340294928272367125889 : Int) = (472949378966823208321 : Int) * 1 * 25340294928272367125889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P03LogP0 * (q11EdgeS005G031082P03LogY ^ 2)) = N3.frac (472949378966823208321) (25340294928272367125889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25340294928272367125889 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (25340294928272367125889 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (472949378966823208321 : Int) * 25340294928272367125889 = (472949378966823208321 : Int) * 25340294928272367125889 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P03LogP0 * (q11EdgeS005G031082P03LogY ^ 2)) = q11EdgeS005G031082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P03LogY ^ 2) 0 q11EdgeS005G031082P03LogP0 q11EdgeS005G031082P03LogP1 q11EdgeS005G031082P03LogP0_exact hBridge19
theorem q11EdgeS005G031082P03LogP2_exact : (q11EdgeS005G031082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G031082P03LogP2 := by
  have hBridge1 : q11EdgeS005G031082P03LogP2 = N3.frac (223681115065103754957509864824111763639041) (642130547051826251781512112233249034374040321) := by simp only [q11EdgeS005G031082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P03LogP1 = N3.frac (472949378966823208321) (25340294928272367125889) := by simp only [q11EdgeS005G031082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P03LogY = N3.frac (21747399361) (159186352833) := by simp only [q11EdgeS005G031082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (159186352833 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (159186352833 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (25340294928272367125889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (21747399361 : Int) * (21747399361 : Int) * (25340294928272367125889 : Int) = (472949378966823208321 : Int) * 159186352833 * 159186352833 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogY) = N3.frac (472949378966823208321) (25340294928272367125889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P03LogY ^ 2) = (q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogY) := pow_two q11EdgeS005G031082P03LogY
  have hBridge10 : (q11EdgeS005G031082P03LogY ^ 2) = N3.frac (472949378966823208321) (25340294928272367125889) := hBridge9.trans hBridge8
  have hInt11 : (25340294928272367125889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (25340294928272367125889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (642130547051826251781512112233249034374040321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (472949378966823208321 : Int) * (472949378966823208321 : Int) * (642130547051826251781512112233249034374040321 : Int) = (223681115065103754957509864824111763639041 : Int) * 25340294928272367125889 * 25340294928272367125889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P03LogP1 * (q11EdgeS005G031082P03LogY ^ 2)) = N3.frac (223681115065103754957509864824111763639041) (642130547051826251781512112233249034374040321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (642130547051826251781512112233249034374040321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (642130547051826251781512112233249034374040321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (223681115065103754957509864824111763639041 : Int) * 642130547051826251781512112233249034374040321 = (223681115065103754957509864824111763639041 : Int) * 642130547051826251781512112233249034374040321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P03LogP1 * (q11EdgeS005G031082P03LogY ^ 2)) = q11EdgeS005G031082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P03LogY ^ 2) 1 q11EdgeS005G031082P03LogP1 q11EdgeS005G031082P03LogP2 q11EdgeS005G031082P03LogP1_exact hBridge19
theorem q11EdgeS005G031082P03LogP3_exact : (q11EdgeS005G031082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G031082P03LogP3 := by
  have hBridge1 : q11EdgeS005G031082P03LogP3 = N3.frac (105789844456647343720681086154191634557822215147073249791660161) (16271777444746153372702339540321097378704803237780633816423368970369) := by simp only [q11EdgeS005G031082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P03LogP2 = N3.frac (223681115065103754957509864824111763639041) (642130547051826251781512112233249034374040321) := by simp only [q11EdgeS005G031082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P03LogY = N3.frac (21747399361) (159186352833) := by simp only [q11EdgeS005G031082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (159186352833 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (159186352833 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (25340294928272367125889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (21747399361 : Int) * (21747399361 : Int) * (25340294928272367125889 : Int) = (472949378966823208321 : Int) * 159186352833 * 159186352833 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogY) = N3.frac (472949378966823208321) (25340294928272367125889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P03LogY ^ 2) = (q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogY) := pow_two q11EdgeS005G031082P03LogY
  have hBridge10 : (q11EdgeS005G031082P03LogY ^ 2) = N3.frac (472949378966823208321) (25340294928272367125889) := hBridge9.trans hBridge8
  have hInt11 : (642130547051826251781512112233249034374040321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (25340294928272367125889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16271777444746153372702339540321097378704803237780633816423368970369 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (223681115065103754957509864824111763639041 : Int) * (472949378966823208321 : Int) * (16271777444746153372702339540321097378704803237780633816423368970369 : Int) = (105789844456647343720681086154191634557822215147073249791660161 : Int) * 642130547051826251781512112233249034374040321 * 25340294928272367125889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P03LogP2 * (q11EdgeS005G031082P03LogY ^ 2)) = N3.frac (105789844456647343720681086154191634557822215147073249791660161) (16271777444746153372702339540321097378704803237780633816423368970369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16271777444746153372702339540321097378704803237780633816423368970369 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (16271777444746153372702339540321097378704803237780633816423368970369 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (105789844456647343720681086154191634557822215147073249791660161 : Int) * 16271777444746153372702339540321097378704803237780633816423368970369 = (105789844456647343720681086154191634557822215147073249791660161 : Int) * 16271777444746153372702339540321097378704803237780633816423368970369 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P03LogP2 * (q11EdgeS005G031082P03LogY ^ 2)) = q11EdgeS005G031082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P03LogY ^ 2) 2 q11EdgeS005G031082P03LogP2 q11EdgeS005G031082P03LogP3 q11EdgeS005G031082P03LogP2_exact hBridge19
theorem q11EdgeS005G031082P03LogP4_exact : (q11EdgeS005G031082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G031082P03LogP4 := by
  have hBridge1 : q11EdgeS005G031082P03LogP4 = N3.frac (50033241236768186003403667284280686651783889113843322244624784969098579686939399681) (412331639457077647813530154604643875446690879416798892126171952512158147240505989733783041) := by simp only [q11EdgeS005G031082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P03LogP3 = N3.frac (105789844456647343720681086154191634557822215147073249791660161) (16271777444746153372702339540321097378704803237780633816423368970369) := by simp only [q11EdgeS005G031082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P03LogY = N3.frac (21747399361) (159186352833) := by simp only [q11EdgeS005G031082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (159186352833 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (159186352833 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (25340294928272367125889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (21747399361 : Int) * (21747399361 : Int) * (25340294928272367125889 : Int) = (472949378966823208321 : Int) * 159186352833 * 159186352833 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogY) = N3.frac (472949378966823208321) (25340294928272367125889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P03LogY ^ 2) = (q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogY) := pow_two q11EdgeS005G031082P03LogY
  have hBridge10 : (q11EdgeS005G031082P03LogY ^ 2) = N3.frac (472949378966823208321) (25340294928272367125889) := hBridge9.trans hBridge8
  have hInt11 : (16271777444746153372702339540321097378704803237780633816423368970369 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (25340294928272367125889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (412331639457077647813530154604643875446690879416798892126171952512158147240505989733783041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (105789844456647343720681086154191634557822215147073249791660161 : Int) * (472949378966823208321 : Int) * (412331639457077647813530154604643875446690879416798892126171952512158147240505989733783041 : Int) = (50033241236768186003403667284280686651783889113843322244624784969098579686939399681 : Int) * 16271777444746153372702339540321097378704803237780633816423368970369 * 25340294928272367125889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P03LogP3 * (q11EdgeS005G031082P03LogY ^ 2)) = N3.frac (50033241236768186003403667284280686651783889113843322244624784969098579686939399681) (412331639457077647813530154604643875446690879416798892126171952512158147240505989733783041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (412331639457077647813530154604643875446690879416798892126171952512158147240505989733783041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (412331639457077647813530154604643875446690879416798892126171952512158147240505989733783041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (50033241236768186003403667284280686651783889113843322244624784969098579686939399681 : Int) * 412331639457077647813530154604643875446690879416798892126171952512158147240505989733783041 = (50033241236768186003403667284280686651783889113843322244624784969098579686939399681 : Int) * 412331639457077647813530154604643875446690879416798892126171952512158147240505989733783041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P03LogP3 * (q11EdgeS005G031082P03LogY ^ 2)) = q11EdgeS005G031082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P03LogY ^ 2) 3 q11EdgeS005G031082P03LogP3 q11EdgeS005G031082P03LogP4 q11EdgeS005G031082P03LogP3_exact hBridge19
theorem q11EdgeS005G031082P03LogP5_exact : (q11EdgeS005G031082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G031082P03LogP5 := by
  have hBridge1 : q11EdgeS005G031082P03LogP5 = N3.frac (23663190370626763115728845906173520159219571586187749456033762321988524284280049459073378598686143945601) (10448605352100414976143392093817188815444745297517170255003437647052822763914011035697134356970595875124260248449) := by simp only [q11EdgeS005G031082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P03LogP4 = N3.frac (50033241236768186003403667284280686651783889113843322244624784969098579686939399681) (412331639457077647813530154604643875446690879416798892126171952512158147240505989733783041) := by simp only [q11EdgeS005G031082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P03LogY = N3.frac (21747399361) (159186352833) := by simp only [q11EdgeS005G031082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (159186352833 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (159186352833 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (25340294928272367125889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (21747399361 : Int) * (21747399361 : Int) * (25340294928272367125889 : Int) = (472949378966823208321 : Int) * 159186352833 * 159186352833 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogY) = N3.frac (472949378966823208321) (25340294928272367125889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P03LogY ^ 2) = (q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogY) := pow_two q11EdgeS005G031082P03LogY
  have hBridge10 : (q11EdgeS005G031082P03LogY ^ 2) = N3.frac (472949378966823208321) (25340294928272367125889) := hBridge9.trans hBridge8
  have hInt11 : (412331639457077647813530154604643875446690879416798892126171952512158147240505989733783041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (25340294928272367125889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10448605352100414976143392093817188815444745297517170255003437647052822763914011035697134356970595875124260248449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (50033241236768186003403667284280686651783889113843322244624784969098579686939399681 : Int) * (472949378966823208321 : Int) * (10448605352100414976143392093817188815444745297517170255003437647052822763914011035697134356970595875124260248449 : Int) = (23663190370626763115728845906173520159219571586187749456033762321988524284280049459073378598686143945601 : Int) * 412331639457077647813530154604643875446690879416798892126171952512158147240505989733783041 * 25340294928272367125889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P03LogP4 * (q11EdgeS005G031082P03LogY ^ 2)) = N3.frac (23663190370626763115728845906173520159219571586187749456033762321988524284280049459073378598686143945601) (10448605352100414976143392093817188815444745297517170255003437647052822763914011035697134356970595875124260248449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10448605352100414976143392093817188815444745297517170255003437647052822763914011035697134356970595875124260248449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10448605352100414976143392093817188815444745297517170255003437647052822763914011035697134356970595875124260248449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (23663190370626763115728845906173520159219571586187749456033762321988524284280049459073378598686143945601 : Int) * 10448605352100414976143392093817188815444745297517170255003437647052822763914011035697134356970595875124260248449 = (23663190370626763115728845906173520159219571586187749456033762321988524284280049459073378598686143945601 : Int) * 10448605352100414976143392093817188815444745297517170255003437647052822763914011035697134356970595875124260248449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P03LogP4 * (q11EdgeS005G031082P03LogY ^ 2)) = q11EdgeS005G031082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P03LogY ^ 2) 4 q11EdgeS005G031082P03LogP4 q11EdgeS005G031082P03LogP5 q11EdgeS005G031082P03LogP4_exact hBridge19
theorem q11EdgeS005G031082P03LogP6_exact : (q11EdgeS005G031082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G031082P03LogP6 := by
  have hBridge1 : q11EdgeS005G031082P03LogP6 = N3.frac (11191491190161638718977259883158841736666666647985006444904177135733392903229456262549848548281007876833295590991988514545921) (264770741211349656375961652572047398105365000891574522135748477500160466366235753403583893060207188765830570694915528081279307199996161) := by simp only [q11EdgeS005G031082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P03LogP5 = N3.frac (23663190370626763115728845906173520159219571586187749456033762321988524284280049459073378598686143945601) (10448605352100414976143392093817188815444745297517170255003437647052822763914011035697134356970595875124260248449) := by simp only [q11EdgeS005G031082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P03LogY = N3.frac (21747399361) (159186352833) := by simp only [q11EdgeS005G031082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (159186352833 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (159186352833 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (25340294928272367125889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (21747399361 : Int) * (21747399361 : Int) * (25340294928272367125889 : Int) = (472949378966823208321 : Int) * 159186352833 * 159186352833 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogY) = N3.frac (472949378966823208321) (25340294928272367125889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P03LogY ^ 2) = (q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogY) := pow_two q11EdgeS005G031082P03LogY
  have hBridge10 : (q11EdgeS005G031082P03LogY ^ 2) = N3.frac (472949378966823208321) (25340294928272367125889) := hBridge9.trans hBridge8
  have hInt11 : (10448605352100414976143392093817188815444745297517170255003437647052822763914011035697134356970595875124260248449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (25340294928272367125889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (264770741211349656375961652572047398105365000891574522135748477500160466366235753403583893060207188765830570694915528081279307199996161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (23663190370626763115728845906173520159219571586187749456033762321988524284280049459073378598686143945601 : Int) * (472949378966823208321 : Int) * (264770741211349656375961652572047398105365000891574522135748477500160466366235753403583893060207188765830570694915528081279307199996161 : Int) = (11191491190161638718977259883158841736666666647985006444904177135733392903229456262549848548281007876833295590991988514545921 : Int) * 10448605352100414976143392093817188815444745297517170255003437647052822763914011035697134356970595875124260248449 * 25340294928272367125889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P03LogP5 * (q11EdgeS005G031082P03LogY ^ 2)) = N3.frac (11191491190161638718977259883158841736666666647985006444904177135733392903229456262549848548281007876833295590991988514545921) (264770741211349656375961652572047398105365000891574522135748477500160466366235753403583893060207188765830570694915528081279307199996161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (264770741211349656375961652572047398105365000891574522135748477500160466366235753403583893060207188765830570694915528081279307199996161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (264770741211349656375961652572047398105365000891574522135748477500160466366235753403583893060207188765830570694915528081279307199996161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11191491190161638718977259883158841736666666647985006444904177135733392903229456262549848548281007876833295590991988514545921 : Int) * 264770741211349656375961652572047398105365000891574522135748477500160466366235753403583893060207188765830570694915528081279307199996161 = (11191491190161638718977259883158841736666666647985006444904177135733392903229456262549848548281007876833295590991988514545921 : Int) * 264770741211349656375961652572047398105365000891574522135748477500160466366235753403583893060207188765830570694915528081279307199996161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P03LogP5 * (q11EdgeS005G031082P03LogY ^ 2)) = q11EdgeS005G031082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P03LogY ^ 2) 5 q11EdgeS005G031082P03LogP5 q11EdgeS005G031082P03LogP6 q11EdgeS005G031082P03LogP5_exact hBridge19
def q11EdgeS005G031082P03LogPositive : QI := ⟨((-459811441715 : Rat) / 1099511627776), ((-57476430211 : Rat) / 137438953472)⟩
theorem q11EdgeS005G031082P03LogPositive_exact : logPos q11EdgeS005G031082P03LogArgument q11EdgeS005G031082P03LogK = q11EdgeS005G031082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G031082P03LogArgument q11EdgeS005G031082P03LogK q11EdgeS005G031082P03LogDown q11EdgeS005G031082P03LogUp q11EdgeS005G031082P03LogY q11EdgeS005G031082P03LogH0 q11EdgeS005G031082P03LogP6 q11EdgeS005G031082P03LogPositive
    q11EdgeS005G031082P03LogDown_exact q11EdgeS005G031082P03LogUp_exact q11EdgeS005G031082P03LogY_exact q11EdgeS005G031082P03LogH0_exact q11EdgeS005G031082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P03LogDown = N3.frac (90466876097) (68719476736) := by simp only [q11EdgeS005G031082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G031082P03LogUp = N3.frac (1447470017553) (1099511627776) := by simp only [q11EdgeS005G031082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G031082P03LogY = N3.frac (21747399361) (159186352833) := by simp only [q11EdgeS005G031082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G031082P03LogH0 = N3.frac (4048023646977065755690351169195701627575427708459046309410513035004795619886276725760389442670052961187428680358668) (4022713060558659765815205956119617693946226939544110548176323494115336764106894248743396727433679411922840195652865) := by simp only [q11EdgeS005G031082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G031082P03LogP6 = N3.frac (11191491190161638718977259883158841736666666647985006444904177135733392903229456262549848548281007876833295590991988514545921) (264770741211349656375961652572047398105365000891574522135748477500160466366235753403583893060207188765830570694915528081279307199996161) := by simp only [q11EdgeS005G031082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (68719476736 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 68719476736 < (90466876097 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G031082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (159186352833 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 159186352833 ≤ (21747399361 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G031082P03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (159186352833 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4022713060558659765815205956119617693946226939544110548176323494115336764106894248743396727433679411922840195652865 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (640361020604008109574660527207420577781593889727358541889153276430991397327736558008284818332155221473757186356671720677316545 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (21747399361 : Int) * (4048023646977065755690351169195701627575427708459046309410513035004795619886276725760389442670052961187428680358668 : Int) * (640361020604008109574660527207420577781593889727358541889153276430991397327736558008284818332155221473757186356671720677316545 : Int) = (88033986873581929396955325130832204459480516526243958003943599464145462895850413358470665604633855901963644284465169714011148 : Int) * 159186352833 * 4022713060558659765815205956119617693946226939544110548176323494115336764106894248743396727433679411922840195652865 := by decide +kernel
  have hBridge21 : (q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogH0) = N3.frac (88033986873581929396955325130832204459480516526243958003943599464145462895850413358470665604633855901963644284465169714011148) (640361020604008109574660527207420577781593889727358541889153276430991397327736558008284818332155221473757186356671720677316545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (640361020604008109574660527207420577781593889727358541889153276430991397327736558008284818332155221473757186356671720677316545 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (640361020604008109574660527207420577781593889727358541889153276430991397327736558008284818332155221473757186356671720677316545 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (88033986873581929396955325130832204459480516526243958003943599464145462895850413358470665604633855901963644284465169714011148 : Int) * (640361020604008109574660527207420577781593889727358541889153276430991397327736558008284818332155221473757186356671720677316545 : Int) = (176067973747163858793910650261664408918961033052487916007887198928290925791700826716941331209267711803927288568930339428022296 : Int) * 1 * 640361020604008109574660527207420577781593889727358541889153276430991397327736558008284818332155221473757186356671720677316545 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogH0)) = N3.frac (176067973747163858793910650261664408918961033052487916007887198928290925791700826716941331209267711803927288568930339428022296) (640361020604008109574660527207420577781593889727358541889153276430991397327736558008284818332155221473757186356671720677316545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (159186352833 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (264770741211349656375961652572047398105365000891574522135748477500160466366235753403583893060207188765830570694915528081279307199996161 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (42147888630324840223997139726011699068000248742175541457614625861883105813093434039362486247397881662960539040938573252277047297960386181191474113 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (21747399361 : Int) * (11191491190161638718977259883158841736666666647985006444904177135733392903229456262549848548281007876833295590991988514545921 : Int) * (42147888630324840223997139726011699068000248742175541457614625861883105813093434039362486247397881662960539040938573252277047297960386181191474113 : Int) = (243385828357558351363798920156539529445484796530389141097489983547879199090054211960554024549533168349080379239063288377355301560556481 : Int) * 159186352833 * 264770741211349656375961652572047398105365000891574522135748477500160466366235753403583893060207188765830570694915528081279307199996161 := by decide +kernel
  have hBridge31 : (q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogP6) = N3.frac (243385828357558351363798920156539529445484796530389141097489983547879199090054211960554024549533168349080379239063288377355301560556481) (42147888630324840223997139726011699068000248742175541457614625861883105813093434039362486247397881662960539040938573252277047297960386181191474113) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (159186352833 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (159186352833 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (25340294928272367125889 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (21747399361 : Int) * (21747399361 : Int) * (25340294928272367125889 : Int) = (472949378966823208321 : Int) * 159186352833 * 159186352833 := by decide +kernel
  have hBridge36 : (q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogY) = N3.frac (472949378966823208321) (25340294928272367125889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G031082P03LogY ^ 2) = (q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogY) := pow_two q11EdgeS005G031082P03LogY
  have hBridge38 : (q11EdgeS005G031082P03LogY ^ 2) = N3.frac (472949378966823208321) (25340294928272367125889) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (25340294928272367125889 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (25340294928272367125889 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 25340294928272367125889 - (472949378966823208321 : Int) * 1) * (25340294928272367125889 : Int) = (24867345549305543917568 : Int) * 1 * 25340294928272367125889 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G031082P03LogY ^ 2)) = N3.frac (24867345549305543917568) (25340294928272367125889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (42147888630324840223997139726011699068000248742175541457614625861883105813093434039362486247397881662960539040938573252277047297960386181191474113 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (25340294928272367125889 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (41361243573158017584635143241142148291778635434007357184220452728187897801772280890331233393861031628795041243343123347695193166335779045592006656 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (24867345549305543917568 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (243385828357558351363798920156539529445484796530389141097489983547879199090054211960554024549533168349080379239063288377355301560556481 : Int) * 25340294928272367125889 * (41361243573158017584635143241142148291778635434007357184220452728187897801772280890331233393861031628795041243343123347695193166335779045592006656 : Int) = (243385828357558351363798920156539529445484796530389141097489983547879199090054211960554024549533168349080379239063288377355301560556481 : Int) * 42147888630324840223997139726011699068000248742175541457614625861883105813093434039362486247397881662960539040938573252277047297960386181191474113 * (24867345549305543917568 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogP6) / ((1 : Rat) - (q11EdgeS005G031082P03LogY ^ 2))) = N3.frac (243385828357558351363798920156539529445484796530389141097489983547879199090054211960554024549533168349080379239063288377355301560556481) (41361243573158017584635143241142148291778635434007357184220452728187897801772280890331233393861031628795041243343123347695193166335779045592006656) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (41361243573158017584635143241142148291778635434007357184220452728187897801772280890331233393861031628795041243343123347695193166335779045592006656 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (20680621786579008792317571620571074145889317717003678592110226364093948900886140445165616696930515814397520621671561673847596583167889522796003328 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (243385828357558351363798920156539529445484796530389141097489983547879199090054211960554024549533168349080379239063288377355301560556481 : Int) * (20680621786579008792317571620571074145889317717003678592110226364093948900886140445165616696930515814397520621671561673847596583167889522796003328 : Int) = (243385828357558351363798920156539529445484796530389141097489983547879199090054211960554024549533168349080379239063288377355301560556481 : Int) * 1 * 41361243573158017584635143241142148291778635434007357184220452728187897801772280890331233393861031628795041243343123347695193166335779045592006656 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogP6) / ((1 : Rat) - (q11EdgeS005G031082P03LogY ^ 2)))) = N3.frac (243385828357558351363798920156539529445484796530389141097489983547879199090054211960554024549533168349080379239063288377355301560556481) (20680621786579008792317571620571074145889317717003678592110226364093948900886140445165616696930515814397520621671561673847596583167889522796003328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge60 : (q11EdgeS005G031082P03LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G031082P03LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge61 : (q11EdgeS005G031082P03LogK : Rat) = N3.frac (-1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G031082P03LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1447470017553 : Int) * 68719476736 - (90466876097 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := by decide +kernel
  have hBridge70 : (q11EdgeS005G031082P03LogUp - q11EdgeS005G031082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1447470017552 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (90466876097 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 68719476736 * (1447470017552 : Int) = (1 : Int) * 1099511627776 * (90466876097 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G031082P03LogUp - q11EdgeS005G031082P03LogDown) / q11EdgeS005G031082P03LogDown) = N3.frac (1) (1447470017552) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (640361020604008109574660527207420577781593889727358541889153276430991397327736558008284818332155221473757186356671720677316545 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (20680621786579008792317571620571074145889317717003678592110226364093948900886140445165616696930515814397520621671561673847596583167889522796003328 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2654013129277639461680755024639954515389129107015472085987479050058723442280388023796254142772749529514348479781183748143774894839879155425487093760 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((176067973747163858793910650261664408918961033052487916007887198928290925791700826716941331209267711803927288568930339428022296 : Int) * 20680621786579008792317571620571074145889317717003678592110226364093948900886140445165616696930515814397520621671561673847596583167889522796003328 - (243385828357558351363798920156539529445484796530389141097489983547879199090054211960554024549533168349080379239063288377355301560556481 : Int) * 640361020604008109574660527207420577781593889727358541889153276430991397327736558008284818332155221473757186356671720677316545) * (2654013129277639461680755024639954515389129107015472085987479050058723442280388023796254142772749529514348479781183748143774894839879155425487093760 : Int) = (729723857191562240995677801447181063927668896183069740343635572957412605046443668612171899144701699324293693329749950648263619428987804412776934293 : Int) * 640361020604008109574660527207420577781593889727358541889153276430991397327736558008284818332155221473757186356671720677316545 * 20680621786579008792317571620571074145889317717003678592110226364093948900886140445165616696930515814397520621671561673847596583167889522796003328 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogP6) / ((1 : Rat) - (q11EdgeS005G031082P03LogY ^ 2))))) = N3.frac (729723857191562240995677801447181063927668896183069740343635572957412605046443668612171899144701699324293693329749950648263619428987804412776934293) (2654013129277639461680755024639954515389129107015472085987479050058723442280388023796254142772749529514348479781183748143774894839879155425487093760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G031082P03LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2654013129277639461680755024639954515389129107015472085987479050058723442280388023796254142772749529514348479781183748143774894839879155425487093760 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (253106415679706522148204328979487849749482069684550484274623780256149620273627092723489202763819649650034759500616431059243669017780223410176000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((729723857191562240995677801447181063927668896183069740343635572957412605046443668612171899144701699324293693329749950648263619428987804412776934293 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 2654013129277639461680755024639954515389129107015472085987479050058723442280388023796254142772749529514348479781183748143774894839879155425487093760) * (253106415679706522148204328979487849749482069684550484274623780256149620273627092723489202763819649650034759500616431059243669017780223410176000000000000000000000 : Int) = (-105848108342772597484384333358031392130894669739306935589659843216082691395666567644668244359897812926211863396681820318334296633982658419879693043097732635384443 : Int) * 2654013129277639461680755024639954515389129107015472085987479050058723442280388023796254142772749529514348479781183748143774894839879155425487093760 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogP6) / ((1 : Rat) - (q11EdgeS005G031082P03LogY ^ 2))))) + ((q11EdgeS005G031082P03LogK : Rat) * L2.hi)) = N3.frac (-105848108342772597484384333358031392130894669739306935589659843216082691395666567644668244359897812926211863396681820318334296633982658419879693043097732635384443) (253106415679706522148204328979487849749482069684550484274623780256149620273627092723489202763819649650034759500616431059243669017780223410176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (640361020604008109574660527207420577781593889727358541889153276430991397327736558008284818332155221473757186356671720677316545 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (20680621786579008792317571620571074145889317717003678592110226364093948900886140445165616696930515814397520621671561673847596583167889522796003328 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (7962039387832918385042265073919863546167387321046416257962437150176170326841164071388762428318248588543045439343551244431324684519637466276461281280 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((176067973747163858793910650261664408918961033052487916007887198928290925791700826716941331209267711803927288568930339428022296 : Int) * 20680621786579008792317571620571074145889317717003678592110226364093948900886140445165616696930515814397520621671561673847596583167889522796003328 + (243385828357558351363798920156539529445484796530389141097489983547879199090054211960554024549533168349080379239063288377355301560556481 : Int) * 640361020604008109574660527207420577781593889727358541889153276430991397327736558008284818332155221473757186356671720677316545) * (7962039387832918385042265073919863546167387321046416257962437150176170326841164071388762428318248588543045439343551244431324684519637466276461281280 : Int) = (2189171571762093810822353334891668360303542126222232514359306357517305102471197989135857440643731696876021619618041743958869590337526995439959293249 : Int) * 640361020604008109574660527207420577781593889727358541889153276430991397327736558008284818332155221473757186356671720677316545 * 20680621786579008792317571620571074145889317717003678592110226364093948900886140445165616696930515814397520621671561673847596583167889522796003328 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogP6) / ((1 : Rat) - (q11EdgeS005G031082P03LogY ^ 2))))) = N3.frac (2189171571762093810822353334891668360303542126222232514359306357517305102471197989135857440643731696876021619618041743958869590337526995439959293249) (7962039387832918385042265073919863546167387321046416257962437150176170326841164071388762428318248588543045439343551244431324684519637466276461281280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (7962039387832918385042265073919863546167387321046416257962437150176170326841164071388762428318248588543045439343551244431324684519637466276461281280 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1447470017552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (7962039387832918385042265073919863546167387321046416257962437150176170326841164071388762428318248588543045439343551244431324684519637466276461281280 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((2189171571762093810822353334891668360303542126222232514359306357517305102471197989135857440643731696876021619618041743958869590337526995439959293249 : Int) * 1447470017552 + (1 : Int) * 7962039387832918385042265073919863546167387321046416257962437150176170326841164071388762428318248588543045439343551244431324684519637466276461281280) * (7962039387832918385042265073919863546167387321046416257962437150176170326841164071388762428318248588543045439343551244431324684519637466276461281280 : Int) = (2189171571767594470104608128885952263172858105402411254333571228105065421230002700440617381264430077259601435500892592034163355200961238499588717889 : Int) * 7962039387832918385042265073919863546167387321046416257962437150176170326841164071388762428318248588543045439343551244431324684519637466276461281280 * 1447470017552 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogP6) / ((1 : Rat) - (q11EdgeS005G031082P03LogY ^ 2))))) + ((q11EdgeS005G031082P03LogUp - q11EdgeS005G031082P03LogDown) / q11EdgeS005G031082P03LogDown)) = N3.frac (2189171571767594470104608128885952263172858105402411254333571228105065421230002700440617381264430077259601435500892592034163355200961238499588717889) (7962039387832918385042265073919863546167387321046416257962437150176170326841164071388762428318248588543045439343551244431324684519637466276461281280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G031082P03LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (7962039387832918385042265073919863546167387321046416257962437150176170326841164071388762428318248588543045439343551244431324684519637466276461281280 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (759319247039119566444612986938463549248446209053651452823871340768448860820881278170467608291458948950104278501849293177731007053340670230528000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((2189171571767594470104608128885952263172858105402411254333571228105065421230002700440617381264430077259601435500892592034163355200961238499588717889 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 7962039387832918385042265073919863546167387321046416257962437150176170326841164071388762428318248588543045439343551244431324684519637466276461281280) * (759319247039119566444612986938463549248446209053651452823871340768448860820881278170467608291458948950104278501849293177731007053340670230528000000000000000000000 : Int) = (-317544325009920676066211398899525810363431605774858797258096971154264421848148333862589990213447583126960450005646715544282489820948469596178420131326466122641551 : Int) * 7962039387832918385042265073919863546167387321046416257962437150176170326841164071388762428318248588543045439343551244431324684519637466276461281280 * 1000000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogP6) / ((1 : Rat) - (q11EdgeS005G031082P03LogY ^ 2))))) + ((q11EdgeS005G031082P03LogUp - q11EdgeS005G031082P03LogDown) / q11EdgeS005G031082P03LogDown)) + ((q11EdgeS005G031082P03LogK : Rat) * L2.lo)) = N3.frac (-317544325009920676066211398899525810363431605774858797258096971154264421848148333862589990213447583126960450005646715544282489820948469596178420131326466122641551) (759319247039119566444612986938463549248446209053651452823871340768448860820881278170467608291458948950104278501849293177731007053340670230528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (253106415679706522148204328979487849749482069684550484274623780256149620273627092723489202763819649650034759500616431059243669017780223410176000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-459811441715 : Int) * 253106415679706522148204328979487849749482069684550484274623780256149620273627092723489202763819649650034759500616431059243669017780223410176000000000000000000000 ≤ (-105848108342772597484384333358031392130894669739306935589659843216082691395666567644668244359897812926211863396681820318334296633982658419879693043097732635384443 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-105848108342772597484384333358031392130894669739306935589659843216082691395666567644668244359897812926211863396681820318334296633982658419879693043097732635384443 : Int) * 1099511627776 < ((-459811441715 : Int)+1) * 253106415679706522148204328979487849749482069684550484274623780256149620273627092723489202763819649650034759500616431059243669017780223410176000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogP6) / ((1 : Rat) - (q11EdgeS005G031082P03LogY ^ 2))))) + ((q11EdgeS005G031082P03LogK : Rat) * L2.hi))) = N3.frac (-459811441715) 1099511627776 := root129_rdn_cert (-459811441715 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (759319247039119566444612986938463549248446209053651452823871340768448860820881278170467608291458948950104278501849293177731007053340670230528000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-459811441688 : Int)-1) * 759319247039119566444612986938463549248446209053651452823871340768448860820881278170467608291458948950104278501849293177731007053340670230528000000000000000000000 < (-317544325009920676066211398899525810363431605774858797258096971154264421848148333862589990213447583126960450005646715544282489820948469596178420131326466122641551 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-317544325009920676066211398899525810363431605774858797258096971154264421848148333862589990213447583126960450005646715544282489820948469596178420131326466122641551 : Int) * 1099511627776 ≤ (-459811441688 : Int) * 759319247039119566444612986938463549248446209053651452823871340768448860820881278170467608291458948950104278501849293177731007053340670230528000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogP6) / ((1 : Rat) - (q11EdgeS005G031082P03LogY ^ 2))))) + ((q11EdgeS005G031082P03LogUp - q11EdgeS005G031082P03LogDown) / q11EdgeS005G031082P03LogDown)) + ((q11EdgeS005G031082P03LogK : Rat) * L2.lo))) = N3.frac (-459811441688) 1099511627776 := root129_rup_cert (-459811441688 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G031082P03LogPositive.lo = N3.frac (-459811441715) (1099511627776) := by simp only [q11EdgeS005G031082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G031082P03LogPositive.hi = N3.frac (-57476430211) (137438953472) := by simp only [q11EdgeS005G031082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-459811441715 : Int) * 1099511627776 = (-459811441715 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogP6) / ((1 : Rat) - (q11EdgeS005G031082P03LogY ^ 2))))) + ((q11EdgeS005G031082P03LogK : Rat) * L2.hi))) = q11EdgeS005G031082P03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-459811441688 : Int) * 137438953472 = (-57476430211 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G031082P03LogY * q11EdgeS005G031082P03LogP6) / ((1 : Rat) - (q11EdgeS005G031082P03LogY ^ 2))))) + ((q11EdgeS005G031082P03LogUp - q11EdgeS005G031082P03LogDown) / q11EdgeS005G031082P03LogDown)) + ((q11EdgeS005G031082P03LogK : Rat) * L2.lo))) = q11EdgeS005G031082P03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G031082P03LogValue : QI := ⟨((-459811441715 : Rat) / 1099511627776), ((-57476430211 : Rat) / 137438953472)⟩
theorem q11EdgeS005G031082P03LogValue_exact : logI q11EdgeS005G031082P03LogArgument = q11EdgeS005G031082P03LogValue := by
  refine q11LogI082_exact q11EdgeS005G031082P03LogArgument q11EdgeS005G031082P03LogK q11EdgeS005G031082P03LogPositive q11EdgeS005G031082P03LogValue q11EdgeS005G031082P03LogK_exact q11EdgeS005G031082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P03LogArgument = N3.frac (8529116217548108862292286519978141118481) (12957591303627946348901867417800501562500) := by simp only [q11EdgeS005G031082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (12957591303627946348901867417800501562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 12957591303627946348901867417800501562500 < (8529116217548108862292286519978141118481 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G031082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G031082P03LogPositive.lo = N3.frac (-459811441715) (1099511627776) := by simp only [q11EdgeS005G031082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G031082P03LogPositive.hi = N3.frac (-57476430211) (137438953472) := by simp only [q11EdgeS005G031082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G031082P03LogValue.lo = N3.frac (-459811441715) (1099511627776) := by simp only [q11EdgeS005G031082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G031082P03LogValue.hi = N3.frac (-57476430211) (137438953472) := by simp only [q11EdgeS005G031082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-459811441715 : Int) * 1099511627776 = (-459811441715 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G031082P03LogPositive.lo = q11EdgeS005G031082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-57476430211 : Int) * 137438953472 = (-57476430211 : Int) * 137438953472 := by decide +kernel
  have hBridge20 : q11EdgeS005G031082P03LogPositive.hi = q11EdgeS005G031082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G031082P03AtanMagnitude : Rat := ((75758715365090382441 : Rat) / 52817925591406250000)
def q11EdgeS005G031082P03AtanReduced : Rat := ((52817925591406250000 : Rat) / 75758715365090382441)
def q11EdgeS005G031082P03AtanRatio : Rat := ((-16004443729646147323 : Rat) / 461488638234580279764)
def q11EdgeS005G031082P03AtanDown : Rat := ((-38131105555 : Rat) / 1099511627776)
def q11EdgeS005G031082P03AtanUp : Rat := ((-19065552777 : Rat) / 549755813888)
def q11EdgeS005G031082P03AtanIndex : Nat := 3
theorem q11EdgeS005G031082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G031082P03AtanArgument = q11EdgeS005G031082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G031082P03AtanArgument = N3.frac (-75758715365090382441) (52817925591406250000) := by simp only [q11EdgeS005G031082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (52817925591406250000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-75758715365090382441 : Int) * 1 < (0 : Int) * 52817925591406250000 := by decide +kernel
  have hBridge6 : q11EdgeS005G031082P03AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G031082P03AtanArgument) = N3.frac (75758715365090382441) (52817925591406250000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-75758715365090382441) (52817925591406250000))
  have hBridge8 : q11EdgeS005G031082P03AtanMagnitude = N3.frac (75758715365090382441) (52817925591406250000) := by simp only [q11EdgeS005G031082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (52817925591406250000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (52817925591406250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (75758715365090382441 : Int) * 52817925591406250000 = (75758715365090382441 : Int) * 52817925591406250000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G031082P03AtanArgument) = q11EdgeS005G031082P03AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G031082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G031082P03AtanMagnitude = q11EdgeS005G031082P03AtanReduced := by
  have hBridge1 : q11EdgeS005G031082P03AtanMagnitude = N3.frac (75758715365090382441) (52817925591406250000) := by simp only [q11EdgeS005G031082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (52817925591406250000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 52817925591406250000 < (75758715365090382441 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G031082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (52817925591406250000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (75758715365090382441 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (75758715365090382441 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 52817925591406250000 * (75758715365090382441 : Int) = (52817925591406250000 : Int) * 1 * (75758715365090382441 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G031082P03AtanMagnitude) = N3.frac (52817925591406250000) (75758715365090382441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G031082P03AtanReduced = N3.frac (52817925591406250000) (75758715365090382441) := by simp only [q11EdgeS005G031082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (75758715365090382441 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (75758715365090382441 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (52817925591406250000 : Int) * 75758715365090382441 = (52817925591406250000 : Int) * 75758715365090382441 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G031082P03AtanMagnitude) = q11EdgeS005G031082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G031082P03AtanIndex_exact : atIdx q11EdgeS005G031082P03AtanReduced = q11EdgeS005G031082P03AtanIndex := by
  have hBridge1 : q11EdgeS005G031082P03AtanReduced = N3.frac (52817925591406250000) (75758715365090382441) := by simp only [q11EdgeS005G031082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (75758715365090382441 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 75758715365090382441 ≤ (52817925591406250000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G031082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (75758715365090382441 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 75758715365090382441 ≤ (52817925591406250000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G031082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (75758715365090382441 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 75758715365090382441 ≤ (52817925591406250000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G031082P03AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G031082P03AtanIndex]
theorem q11EdgeS005G031082P03AtanRatio_exact : (q11EdgeS005G031082P03AtanReduced - (q11EdgeS005G031082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G031082P03AtanReduced * ((q11EdgeS005G031082P03AtanIndex : Rat) / 4)) = q11EdgeS005G031082P03AtanRatio := by
  have hBridge1 : q11EdgeS005G031082P03AtanReduced = N3.frac (52817925591406250000) (75758715365090382441) := by simp only [q11EdgeS005G031082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G031082P03AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G031082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G031082P03AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G031082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (75758715365090382441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (303034861460361529764 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((52817925591406250000 : Int) * 4 - (3 : Int) * 75758715365090382441) * (303034861460361529764 : Int) = (-16004443729646147323 : Int) * 75758715365090382441 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G031082P03AtanReduced - ((q11EdgeS005G031082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-16004443729646147323) (303034861460361529764) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (75758715365090382441 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (25252905121696794147 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (52817925591406250000 : Int) * (3 : Int) * (25252905121696794147 : Int) = (13204481397851562500 : Int) * 75758715365090382441 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G031082P03AtanReduced * ((q11EdgeS005G031082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (13204481397851562500) (25252905121696794147) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (25252905121696794147 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (25252905121696794147 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 25252905121696794147 + (13204481397851562500 : Int) * 1) * (25252905121696794147 : Int) = (38457386519548356647 : Int) * 1 * 25252905121696794147 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G031082P03AtanReduced * ((q11EdgeS005G031082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (38457386519548356647) (25252905121696794147) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (303034861460361529764 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (25252905121696794147 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (461488638234580279764 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (38457386519548356647 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-16004443729646147323 : Int) * 25252905121696794147 * (461488638234580279764 : Int) = (-16004443729646147323 : Int) * 303034861460361529764 * (38457386519548356647 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G031082P03AtanReduced - ((q11EdgeS005G031082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G031082P03AtanReduced * ((q11EdgeS005G031082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-16004443729646147323) (461488638234580279764) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G031082P03AtanRatio = N3.frac (-16004443729646147323) (461488638234580279764) := by simp only [q11EdgeS005G031082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (461488638234580279764 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (461488638234580279764 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-16004443729646147323 : Int) * 461488638234580279764 = (-16004443729646147323 : Int) * 461488638234580279764 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G031082P03AtanReduced - ((q11EdgeS005G031082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G031082P03AtanReduced * ((q11EdgeS005G031082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G031082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G031082P03AtanDown_exact : rdn q11EdgeS005G031082P03AtanRatio = q11EdgeS005G031082P03AtanDown := by
  have hBridge1 : q11EdgeS005G031082P03AtanRatio = N3.frac (-16004443729646147323) (461488638234580279764) := by simp only [q11EdgeS005G031082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (461488638234580279764 : Nat) := by decide +kernel
  have hInt3 : (-38131105555 : Int) * 461488638234580279764 ≤ (-16004443729646147323 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-16004443729646147323 : Int) * 1099511627776 < ((-38131105555 : Int)+1) * 461488638234580279764 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G031082P03AtanRatio) = N3.frac (-38131105555) 1099511627776 := root129_rdn_cert (-38131105555 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G031082P03AtanDown = N3.frac (-38131105555) (1099511627776) := by simp only [q11EdgeS005G031082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-38131105555 : Int) * 1099511627776 = (-38131105555 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G031082P03AtanRatio) = q11EdgeS005G031082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G031082P03AtanUp_exact : rup q11EdgeS005G031082P03AtanRatio = q11EdgeS005G031082P03AtanUp := by
  have hBridge1 : q11EdgeS005G031082P03AtanRatio = N3.frac (-16004443729646147323) (461488638234580279764) := by simp only [q11EdgeS005G031082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (461488638234580279764 : Nat) := by decide +kernel
  have hInt3 : ((-38131105554 : Int)-1) * 461488638234580279764 < (-16004443729646147323 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-16004443729646147323 : Int) * 1099511627776 ≤ (-38131105554 : Int) * 461488638234580279764 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G031082P03AtanRatio) = N3.frac (-38131105554) 1099511627776 := root129_rup_cert (-38131105554 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G031082P03AtanUp = N3.frac (-19065552777) (549755813888) := by simp only [q11EdgeS005G031082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-38131105554 : Int) * 549755813888 = (-19065552777 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G031082P03AtanRatio) = q11EdgeS005G031082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G031082P03AtanH0 : Rat := ((1788782269532931467875001127756302873746177072535886662637978434332749792289877921097451523294310501867900705145720241086793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS005G031082P03AtanH1 : Rat := ((493057252699150233974269079360952811167842473587913655034193637940165848970734118132021821156885791 : Rat) / (693 * 2 ^ 320))
def q11EdgeS005G031082P03AtanH2 : Rat := ((1223374125903818011211497293858483364825049471213231537529128333628690644893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G031082P03AtanH3 : Rat := ((144553448113744088798069365257111622844241321489199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G031082P03AtanH4 : Rat := ((13285098184863301955045711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G031082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G031082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G031082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G031082P03AtanP1 : Rat := ((1453981210846551858025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G031082P03AtanP2 : Rat := ((2114061361494805090434525468825579756900625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G031082P03AtanP3 : Rat := ((3073805498190126687656439207631409424133355345108301909033765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G031082P03AtanP4 : Rat := ((4469255440165268967072314065549055352582647613390123633521222550239095072306125390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G031082P03AtanP5 : Rat := ((6498213436474036869579501019675974832631989052432995982206024755417780365711132527328032327272222666015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G031082P03AtanP6 : Rat := ((9448280240703852919705931300399588883738885505181029675521666238726168446698983136268893751562942166642389294293296367431640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G031082P03AtanH6_exact : hsum (-q11EdgeS005G031082P03AtanDown ^ 2) 6 0 = q11EdgeS005G031082P03AtanH6 := by
  have hBridge1 : q11EdgeS005G031082P03AtanDown = N3.frac (-38131105555) (1099511627776) := by simp only [q11EdgeS005G031082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38131105555 : Int) * (-38131105555 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1453981210846551858025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082P03AtanDown * q11EdgeS005G031082P03AtanDown) = N3.frac (1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P03AtanDown ^ 2) = (q11EdgeS005G031082P03AtanDown * q11EdgeS005G031082P03AtanDown) := pow_two q11EdgeS005G031082P03AtanDown
  have hBridge8 : (q11EdgeS005G031082P03AtanDown ^ 2) = N3.frac (1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P03AtanDown ^ 2)) = N3.frac (-1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G031082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G031082P03AtanH5_exact : hsum (-q11EdgeS005G031082P03AtanDown ^ 2) 5 1 = q11EdgeS005G031082P03AtanH5 := by
  have hBridge1 : q11EdgeS005G031082P03AtanDown = N3.frac (-38131105555) (1099511627776) := by simp only [q11EdgeS005G031082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38131105555 : Int) * (-38131105555 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1453981210846551858025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082P03AtanDown * q11EdgeS005G031082P03AtanDown) = N3.frac (1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P03AtanDown ^ 2) = (q11EdgeS005G031082P03AtanDown * q11EdgeS005G031082P03AtanDown) := pow_two q11EdgeS005G031082P03AtanDown
  have hBridge8 : (q11EdgeS005G031082P03AtanDown ^ 2) = N3.frac (1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P03AtanDown ^ 2)) = N3.frac (-1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1453981210846551858025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P03AtanDown ^ 2)) * q11EdgeS005G031082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G031082P03AtanDown ^ 2)) * q11EdgeS005G031082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G031082P03AtanDown ^ 2)) * q11EdgeS005G031082P03AtanH6)) = q11EdgeS005G031082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P03AtanDown ^ 2) 5 0 q11EdgeS005G031082P03AtanH6 q11EdgeS005G031082P03AtanH5 q11EdgeS005G031082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dfff4c5a20d58876 : q11EdgeS005G031082P03AtanH4 = N3.frac (13285098184863301955045711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G031082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P03AtanH4_exact : hsum (-q11EdgeS005G031082P03AtanDown ^ 2) 4 2 = q11EdgeS005G031082P03AtanH4 := by
  have hBridge1 : q11EdgeS005G031082P03AtanDown = N3.frac (-38131105555) (1099511627776) := by simp only [q11EdgeS005G031082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38131105555 : Int) * (-38131105555 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1453981210846551858025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082P03AtanDown * q11EdgeS005G031082P03AtanDown) = N3.frac (1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P03AtanDown ^ 2) = (q11EdgeS005G031082P03AtanDown * q11EdgeS005G031082P03AtanDown) := pow_two q11EdgeS005G031082P03AtanDown
  have hBridge8 : (q11EdgeS005G031082P03AtanDown ^ 2) = N3.frac (1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P03AtanDown ^ 2)) = N3.frac (-1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P03AtanH4 = N3.frac (13285098184863301955045711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dfff4c5a20d58876
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1453981210846551858025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1453981210846551858025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P03AtanDown ^ 2)) * q11EdgeS005G031082P03AtanH5) = N3.frac (-1453981210846551858025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1453981210846551858025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13285098184863301955045711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G031082P03AtanDown ^ 2)) * q11EdgeS005G031082P03AtanH5)) = N3.frac (13285098184863301955045711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13285098184863301955045711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13285098184863301955045711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G031082P03AtanDown ^ 2)) * q11EdgeS005G031082P03AtanH5)) = q11EdgeS005G031082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P03AtanDown ^ 2) 4 1 q11EdgeS005G031082P03AtanH5 q11EdgeS005G031082P03AtanH4 q11EdgeS005G031082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7da5f1764b9c123d : q11EdgeS005G031082P03AtanH3 = N3.frac (144553448113744088798069365257111622844241321489199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G031082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P03AtanH3_exact : hsum (-q11EdgeS005G031082P03AtanDown ^ 2) 3 3 = q11EdgeS005G031082P03AtanH3 := by
  have hBridge1 : q11EdgeS005G031082P03AtanDown = N3.frac (-38131105555) (1099511627776) := by simp only [q11EdgeS005G031082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38131105555 : Int) * (-38131105555 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1453981210846551858025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082P03AtanDown * q11EdgeS005G031082P03AtanDown) = N3.frac (1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P03AtanDown ^ 2) = (q11EdgeS005G031082P03AtanDown * q11EdgeS005G031082P03AtanDown) := pow_two q11EdgeS005G031082P03AtanDown
  have hBridge8 : (q11EdgeS005G031082P03AtanDown ^ 2) = N3.frac (1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P03AtanDown ^ 2)) = N3.frac (-1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P03AtanH3 = N3.frac (144553448113744088798069365257111622844241321489199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7da5f1764b9c123d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P03AtanH4 = N3.frac (13285098184863301955045711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dfff4c5a20d58876
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1453981210846551858025 : Int) * (13285098184863301955045711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-19316283145042872013633311685770871670857180775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P03AtanDown ^ 2)) * q11EdgeS005G031082P03AtanH4) = N3.frac (-19316283145042872013633311685770871670857180775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-19316283145042872013633311685770871670857180775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144553448113744088798069365257111622844241321489199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G031082P03AtanDown ^ 2)) * q11EdgeS005G031082P03AtanH4)) = N3.frac (144553448113744088798069365257111622844241321489199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144553448113744088798069365257111622844241321489199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144553448113744088798069365257111622844241321489199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G031082P03AtanDown ^ 2)) * q11EdgeS005G031082P03AtanH4)) = q11EdgeS005G031082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P03AtanDown ^ 2) 3 2 q11EdgeS005G031082P03AtanH4 q11EdgeS005G031082P03AtanH3 q11EdgeS005G031082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b4510f64b3992705 : q11EdgeS005G031082P03AtanH2 = N3.frac (1223374125903818011211497293858483364825049471213231537529128333628690644893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G031082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P03AtanH2_exact : hsum (-q11EdgeS005G031082P03AtanDown ^ 2) 2 4 = q11EdgeS005G031082P03AtanH2 := by
  have hBridge1 : q11EdgeS005G031082P03AtanDown = N3.frac (-38131105555) (1099511627776) := by simp only [q11EdgeS005G031082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38131105555 : Int) * (-38131105555 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1453981210846551858025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082P03AtanDown * q11EdgeS005G031082P03AtanDown) = N3.frac (1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P03AtanDown ^ 2) = (q11EdgeS005G031082P03AtanDown * q11EdgeS005G031082P03AtanDown) := pow_two q11EdgeS005G031082P03AtanDown
  have hBridge8 : (q11EdgeS005G031082P03AtanDown ^ 2) = N3.frac (1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P03AtanDown ^ 2)) = N3.frac (-1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P03AtanH2 = N3.frac (1223374125903818011211497293858483364825049471213231537529128333628690644893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b4510f64b3992705
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P03AtanH3 = N3.frac (144553448113744088798069365257111622844241321489199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7da5f1764b9c123d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1453981210846551858025 : Int) * (144553448113744088798069365257111622844241321489199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-210177997520465837945574831271833328679373864314480089828952773418971975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P03AtanDown ^ 2)) * q11EdgeS005G031082P03AtanH3) = N3.frac (-210177997520465837945574831271833328679373864314480089828952773418971975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-210177997520465837945574831271833328679373864314480089828952773418971975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223374125903818011211497293858483364825049471213231537529128333628690644893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G031082P03AtanDown ^ 2)) * q11EdgeS005G031082P03AtanH3)) = N3.frac (1223374125903818011211497293858483364825049471213231537529128333628690644893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223374125903818011211497293858483364825049471213231537529128333628690644893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223374125903818011211497293858483364825049471213231537529128333628690644893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G031082P03AtanDown ^ 2)) * q11EdgeS005G031082P03AtanH3)) = q11EdgeS005G031082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P03AtanDown ^ 2) 2 3 q11EdgeS005G031082P03AtanH3 q11EdgeS005G031082P03AtanH2 q11EdgeS005G031082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_90e85169d2d1104d : q11EdgeS005G031082P03AtanH1 = N3.frac (493057252699150233974269079360952811167842473587913655034193637940165848970734118132021821156885791) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G031082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P03AtanH1_exact : hsum (-q11EdgeS005G031082P03AtanDown ^ 2) 1 5 = q11EdgeS005G031082P03AtanH1 := by
  have hBridge1 : q11EdgeS005G031082P03AtanDown = N3.frac (-38131105555) (1099511627776) := by simp only [q11EdgeS005G031082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38131105555 : Int) * (-38131105555 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1453981210846551858025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082P03AtanDown * q11EdgeS005G031082P03AtanDown) = N3.frac (1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P03AtanDown ^ 2) = (q11EdgeS005G031082P03AtanDown * q11EdgeS005G031082P03AtanDown) := pow_two q11EdgeS005G031082P03AtanDown
  have hBridge8 : (q11EdgeS005G031082P03AtanDown ^ 2) = N3.frac (1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P03AtanDown ^ 2)) = N3.frac (-1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P03AtanH1 = N3.frac (493057252699150233974269079360952811167842473587913655034193637940165848970734118132021821156885791) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_90e85169d2d1104d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P03AtanH2 = N3.frac (1223374125903818011211497293858483364825049471213231537529128333628690644893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b4510f64b3992705
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1453981210846551858025 : Int) * (1223374125903818011211497293858483364825049471213231537529128333628690644893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-355752598579995058980934764213727305382271076473134823572973466766907684593848923282420925463265 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P03AtanDown ^ 2)) * q11EdgeS005G031082P03AtanH2) = N3.frac (-355752598579995058980934764213727305382271076473134823572973466766907684593848923282420925463265) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-355752598579995058980934764213727305382271076473134823572973466766907684593848923282420925463265 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493057252699150233974269079360952811167842473587913655034193637940165848970734118132021821156885791 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G031082P03AtanDown ^ 2)) * q11EdgeS005G031082P03AtanH2)) = N3.frac (493057252699150233974269079360952811167842473587913655034193637940165848970734118132021821156885791) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493057252699150233974269079360952811167842473587913655034193637940165848970734118132021821156885791 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493057252699150233974269079360952811167842473587913655034193637940165848970734118132021821156885791 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G031082P03AtanDown ^ 2)) * q11EdgeS005G031082P03AtanH2)) = q11EdgeS005G031082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P03AtanDown ^ 2) 1 4 q11EdgeS005G031082P03AtanH2 q11EdgeS005G031082P03AtanH1 q11EdgeS005G031082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6fde980f509fa54e : q11EdgeS005G031082P03AtanH0 = N3.frac (1788782269532931467875001127756302873746177072535886662637978434332749792289877921097451523294310501867900705145720241086793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G031082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P03AtanH0_exact : hsum (-q11EdgeS005G031082P03AtanDown ^ 2) 0 6 = q11EdgeS005G031082P03AtanH0 := by
  have hBridge1 : q11EdgeS005G031082P03AtanDown = N3.frac (-38131105555) (1099511627776) := by simp only [q11EdgeS005G031082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38131105555 : Int) * (-38131105555 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1453981210846551858025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082P03AtanDown * q11EdgeS005G031082P03AtanDown) = N3.frac (1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P03AtanDown ^ 2) = (q11EdgeS005G031082P03AtanDown * q11EdgeS005G031082P03AtanDown) := pow_two q11EdgeS005G031082P03AtanDown
  have hBridge8 : (q11EdgeS005G031082P03AtanDown ^ 2) = N3.frac (1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P03AtanDown ^ 2)) = N3.frac (-1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P03AtanH0 = N3.frac (1788782269532931467875001127756302873746177072535886662637978434332749792289877921097451523294310501867900705145720241086793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6fde980f509fa54e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P03AtanH1 = N3.frac (493057252699150233974269079360952811167842473587913655034193637940165848970734118132021821156885791) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_90e85169d2d1104d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1453981210846551858025 : Int) * (493057252699150233974269079360952811167842473587913655034193637940165848970734118132021821156885791 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-716895981296184756550858441784355164309041894765231753668499749919009767793026780892706528825015317180193031393771822775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P03AtanDown ^ 2)) * q11EdgeS005G031082P03AtanH1) = N3.frac (-716895981296184756550858441784355164309041894765231753668499749919009767793026780892706528825015317180193031393771822775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-716895981296184756550858441784355164309041894765231753668499749919009767793026780892706528825015317180193031393771822775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1788782269532931467875001127756302873746177072535886662637978434332749792289877921097451523294310501867900705145720241086793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G031082P03AtanDown ^ 2)) * q11EdgeS005G031082P03AtanH1)) = N3.frac (1788782269532931467875001127756302873746177072535886662637978434332749792289877921097451523294310501867900705145720241086793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1788782269532931467875001127756302873746177072535886662637978434332749792289877921097451523294310501867900705145720241086793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1788782269532931467875001127756302873746177072535886662637978434332749792289877921097451523294310501867900705145720241086793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G031082P03AtanDown ^ 2)) * q11EdgeS005G031082P03AtanH1)) = q11EdgeS005G031082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P03AtanDown ^ 2) 0 5 q11EdgeS005G031082P03AtanH1 q11EdgeS005G031082P03AtanH0 q11EdgeS005G031082P03AtanH1_exact hBridge33
theorem q11EdgeS005G031082P03AtanP0_exact : (q11EdgeS005G031082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G031082P03AtanP0 := by
  have hBridge1 : q11EdgeS005G031082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G031082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_54df4bbc9ba50044 : q11EdgeS005G031082P03AtanP1 = N3.frac (1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G031082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P03AtanP1_exact : (q11EdgeS005G031082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G031082P03AtanP1 := by
  have hBridge1 : q11EdgeS005G031082P03AtanP1 = N3.frac (1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_54df4bbc9ba50044
  have hBridge2 : q11EdgeS005G031082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P03AtanDown = N3.frac (-38131105555) (1099511627776) := by simp only [q11EdgeS005G031082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38131105555 : Int) * (-38131105555 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1453981210846551858025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082P03AtanDown * q11EdgeS005G031082P03AtanDown) = N3.frac (1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P03AtanDown ^ 2) = (q11EdgeS005G031082P03AtanDown * q11EdgeS005G031082P03AtanDown) := pow_two q11EdgeS005G031082P03AtanDown
  have hBridge10 : (q11EdgeS005G031082P03AtanDown ^ 2) = N3.frac (1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1453981210846551858025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1453981210846551858025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P03AtanP0 * (q11EdgeS005G031082P03AtanDown ^ 2)) = N3.frac (1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1453981210846551858025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1453981210846551858025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P03AtanP0 * (q11EdgeS005G031082P03AtanDown ^ 2)) = q11EdgeS005G031082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P03AtanDown ^ 2) 0 q11EdgeS005G031082P03AtanP0 q11EdgeS005G031082P03AtanP1 q11EdgeS005G031082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0237d1f0c4d69674 : q11EdgeS005G031082P03AtanP2 = N3.frac (2114061361494805090434525468825579756900625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G031082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P03AtanP2_exact : (q11EdgeS005G031082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G031082P03AtanP2 := by
  have hBridge1 : q11EdgeS005G031082P03AtanP2 = N3.frac (2114061361494805090434525468825579756900625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0237d1f0c4d69674
  have hBridge2 : q11EdgeS005G031082P03AtanP1 = N3.frac (1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_54df4bbc9ba50044
  have hBridge3 : q11EdgeS005G031082P03AtanDown = N3.frac (-38131105555) (1099511627776) := by simp only [q11EdgeS005G031082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38131105555 : Int) * (-38131105555 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1453981210846551858025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082P03AtanDown * q11EdgeS005G031082P03AtanDown) = N3.frac (1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P03AtanDown ^ 2) = (q11EdgeS005G031082P03AtanDown * q11EdgeS005G031082P03AtanDown) := pow_two q11EdgeS005G031082P03AtanDown
  have hBridge10 : (q11EdgeS005G031082P03AtanDown ^ 2) = N3.frac (1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1453981210846551858025 : Int) * (1453981210846551858025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2114061361494805090434525468825579756900625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P03AtanP1 * (q11EdgeS005G031082P03AtanDown ^ 2)) = N3.frac (2114061361494805090434525468825579756900625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2114061361494805090434525468825579756900625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2114061361494805090434525468825579756900625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P03AtanP1 * (q11EdgeS005G031082P03AtanDown ^ 2)) = q11EdgeS005G031082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P03AtanDown ^ 2) 1 q11EdgeS005G031082P03AtanP1 q11EdgeS005G031082P03AtanP2 q11EdgeS005G031082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1838e19cea7d92b8 : q11EdgeS005G031082P03AtanP3 = N3.frac (3073805498190126687656439207631409424133355345108301909033765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G031082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P03AtanP3_exact : (q11EdgeS005G031082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G031082P03AtanP3 := by
  have hBridge1 : q11EdgeS005G031082P03AtanP3 = N3.frac (3073805498190126687656439207631409424133355345108301909033765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1838e19cea7d92b8
  have hBridge2 : q11EdgeS005G031082P03AtanP2 = N3.frac (2114061361494805090434525468825579756900625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0237d1f0c4d69674
  have hBridge3 : q11EdgeS005G031082P03AtanDown = N3.frac (-38131105555) (1099511627776) := by simp only [q11EdgeS005G031082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38131105555 : Int) * (-38131105555 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1453981210846551858025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082P03AtanDown * q11EdgeS005G031082P03AtanDown) = N3.frac (1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P03AtanDown ^ 2) = (q11EdgeS005G031082P03AtanDown * q11EdgeS005G031082P03AtanDown) := pow_two q11EdgeS005G031082P03AtanDown
  have hBridge10 : (q11EdgeS005G031082P03AtanDown ^ 2) = N3.frac (1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2114061361494805090434525468825579756900625 : Int) * (1453981210846551858025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3073805498190126687656439207631409424133355345108301909033765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P03AtanP2 * (q11EdgeS005G031082P03AtanDown ^ 2)) = N3.frac (3073805498190126687656439207631409424133355345108301909033765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3073805498190126687656439207631409424133355345108301909033765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3073805498190126687656439207631409424133355345108301909033765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P03AtanP2 * (q11EdgeS005G031082P03AtanDown ^ 2)) = q11EdgeS005G031082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P03AtanDown ^ 2) 2 q11EdgeS005G031082P03AtanP2 q11EdgeS005G031082P03AtanP3 q11EdgeS005G031082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8641e7bc095638e4 : q11EdgeS005G031082P03AtanP4 = N3.frac (4469255440165268967072314065549055352582647613390123633521222550239095072306125390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G031082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P03AtanP4_exact : (q11EdgeS005G031082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G031082P03AtanP4 := by
  have hBridge1 : q11EdgeS005G031082P03AtanP4 = N3.frac (4469255440165268967072314065549055352582647613390123633521222550239095072306125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8641e7bc095638e4
  have hBridge2 : q11EdgeS005G031082P03AtanP3 = N3.frac (3073805498190126687656439207631409424133355345108301909033765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1838e19cea7d92b8
  have hBridge3 : q11EdgeS005G031082P03AtanDown = N3.frac (-38131105555) (1099511627776) := by simp only [q11EdgeS005G031082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38131105555 : Int) * (-38131105555 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1453981210846551858025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082P03AtanDown * q11EdgeS005G031082P03AtanDown) = N3.frac (1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P03AtanDown ^ 2) = (q11EdgeS005G031082P03AtanDown * q11EdgeS005G031082P03AtanDown) := pow_two q11EdgeS005G031082P03AtanDown
  have hBridge10 : (q11EdgeS005G031082P03AtanDown ^ 2) = N3.frac (1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3073805498190126687656439207631409424133355345108301909033765625 : Int) * (1453981210846551858025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4469255440165268967072314065549055352582647613390123633521222550239095072306125390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P03AtanP3 * (q11EdgeS005G031082P03AtanDown ^ 2)) = N3.frac (4469255440165268967072314065549055352582647613390123633521222550239095072306125390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4469255440165268967072314065549055352582647613390123633521222550239095072306125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4469255440165268967072314065549055352582647613390123633521222550239095072306125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P03AtanP3 * (q11EdgeS005G031082P03AtanDown ^ 2)) = q11EdgeS005G031082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P03AtanDown ^ 2) 3 q11EdgeS005G031082P03AtanP3 q11EdgeS005G031082P03AtanP4 q11EdgeS005G031082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e5e6ba7646f2d260 : q11EdgeS005G031082P03AtanP5 = N3.frac (6498213436474036869579501019675974832631989052432995982206024755417780365711132527328032327272222666015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G031082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P03AtanP5_exact : (q11EdgeS005G031082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G031082P03AtanP5 := by
  have hBridge1 : q11EdgeS005G031082P03AtanP5 = N3.frac (6498213436474036869579501019675974832631989052432995982206024755417780365711132527328032327272222666015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e5e6ba7646f2d260
  have hBridge2 : q11EdgeS005G031082P03AtanP4 = N3.frac (4469255440165268967072314065549055352582647613390123633521222550239095072306125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8641e7bc095638e4
  have hBridge3 : q11EdgeS005G031082P03AtanDown = N3.frac (-38131105555) (1099511627776) := by simp only [q11EdgeS005G031082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38131105555 : Int) * (-38131105555 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1453981210846551858025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082P03AtanDown * q11EdgeS005G031082P03AtanDown) = N3.frac (1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P03AtanDown ^ 2) = (q11EdgeS005G031082P03AtanDown * q11EdgeS005G031082P03AtanDown) := pow_two q11EdgeS005G031082P03AtanDown
  have hBridge10 : (q11EdgeS005G031082P03AtanDown ^ 2) = N3.frac (1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4469255440165268967072314065549055352582647613390123633521222550239095072306125390625 : Int) * (1453981210846551858025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (6498213436474036869579501019675974832631989052432995982206024755417780365711132527328032327272222666015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P03AtanP4 * (q11EdgeS005G031082P03AtanDown ^ 2)) = N3.frac (6498213436474036869579501019675974832631989052432995982206024755417780365711132527328032327272222666015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6498213436474036869579501019675974832631989052432995982206024755417780365711132527328032327272222666015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (6498213436474036869579501019675974832631989052432995982206024755417780365711132527328032327272222666015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P03AtanP4 * (q11EdgeS005G031082P03AtanDown ^ 2)) = q11EdgeS005G031082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P03AtanDown ^ 2) 4 q11EdgeS005G031082P03AtanP4 q11EdgeS005G031082P03AtanP5 q11EdgeS005G031082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_833ac19e0f6956af : q11EdgeS005G031082P03AtanP6 = N3.frac (9448280240703852919705931300399588883738885505181029675521666238726168446698983136268893751562942166642389294293296367431640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G031082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P03AtanP6_exact : (q11EdgeS005G031082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G031082P03AtanP6 := by
  have hBridge1 : q11EdgeS005G031082P03AtanP6 = N3.frac (9448280240703852919705931300399588883738885505181029675521666238726168446698983136268893751562942166642389294293296367431640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_833ac19e0f6956af
  have hBridge2 : q11EdgeS005G031082P03AtanP5 = N3.frac (6498213436474036869579501019675974832631989052432995982206024755417780365711132527328032327272222666015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e5e6ba7646f2d260
  have hBridge3 : q11EdgeS005G031082P03AtanDown = N3.frac (-38131105555) (1099511627776) := by simp only [q11EdgeS005G031082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38131105555 : Int) * (-38131105555 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1453981210846551858025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082P03AtanDown * q11EdgeS005G031082P03AtanDown) = N3.frac (1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P03AtanDown ^ 2) = (q11EdgeS005G031082P03AtanDown * q11EdgeS005G031082P03AtanDown) := pow_two q11EdgeS005G031082P03AtanDown
  have hBridge10 : (q11EdgeS005G031082P03AtanDown ^ 2) = N3.frac (1453981210846551858025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6498213436474036869579501019675974832631989052432995982206024755417780365711132527328032327272222666015625 : Int) * (1453981210846551858025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (9448280240703852919705931300399588883738885505181029675521666238726168446698983136268893751562942166642389294293296367431640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P03AtanP5 * (q11EdgeS005G031082P03AtanDown ^ 2)) = N3.frac (9448280240703852919705931300399588883738885505181029675521666238726168446698983136268893751562942166642389294293296367431640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9448280240703852919705931300399588883738885505181029675521666238726168446698983136268893751562942166642389294293296367431640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (9448280240703852919705931300399588883738885505181029675521666238726168446698983136268893751562942166642389294293296367431640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P03AtanP5 * (q11EdgeS005G031082P03AtanDown ^ 2)) = q11EdgeS005G031082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P03AtanDown ^ 2) 5 q11EdgeS005G031082P03AtanP5 q11EdgeS005G031082P03AtanP6 q11EdgeS005G031082P03AtanP5_exact hBridge19
def q11EdgeS005G031082P03AtanSeries : QI := ⟨((-1071963218784097164412597680826164539656241106872911083306871501522779844148580690082707468097814788788200809311657220793381015187991449545185620677977635122495 : Rat) / (9009 * 2 ^ 520)), ((-1071963218755973331223462014369949529690402968542912382197032212593711063169222695804530761740590957355297296949036219311022797202640253651499453770333442708161 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS005G031082P03AtanShifted : QI := ⟨((8977264227868449736397024032358348740881568082725670621564950185648062718332827386538315898024655799875641387964291196729342437318641104363394989461091643665563651098047357109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((8977264227881860225107455201637577590973013104583628860575298248277077830349493491298523067379494444437260947378191821731847477115477061613377052231262292257743779057507295051 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G031082P03AtanPositive : QI := ⟨((14184108750578636704865513426227820865956419709348297697312484078395539323835208161310082880320392907049415878619661272678381738344255033793726719747352651885741140674638717109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((14184108750592047193649669535473390571315236796153055538228631461506559362573011695908235223104755834273393888687972074060317623484353962743013878178078004242964860396730376011 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G031082P03AtanValue : QI := ⟨((-1057687704327 : Rat) / 1099511627776), ((-1057687704325 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ae2a0d3d28c3d187 : q11EdgeS005G031082P03AtanSeries.lo = N3.frac (-1071963218784097164412597680826164539656241106872911083306871501522779844148580690082707468097814788788200809311657220793381015187991449545185620677977635122495) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_13c5363738ccbd42 : q11EdgeS005G031082P03AtanSeries.hi = N3.frac (-1071963218755973331223462014369949529690402968542912382197032212593711063169222695804530761740590957355297296949036219311022797202640253651499453770333442708161) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P03AtanSeries_exact : atser q11EdgeS005G031082P03AtanRatio = q11EdgeS005G031082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G031082P03AtanRatio q11EdgeS005G031082P03AtanDown q11EdgeS005G031082P03AtanUp q11EdgeS005G031082P03AtanH0 q11EdgeS005G031082P03AtanP6 q11EdgeS005G031082P03AtanSeries
    q11EdgeS005G031082P03AtanDown_exact q11EdgeS005G031082P03AtanUp_exact q11EdgeS005G031082P03AtanH0_exact q11EdgeS005G031082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P03AtanDown = N3.frac (-38131105555) (1099511627776) := by simp only [q11EdgeS005G031082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G031082P03AtanUp = N3.frac (-19065552777) (549755813888) := by simp only [q11EdgeS005G031082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G031082P03AtanH0 = N3.frac (1788782269532931467875001127756302873746177072535886662637978434332749792289877921097451523294310501867900705145720241086793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6fde980f509fa54e
  have hBridge7 : q11EdgeS005G031082P03AtanP6 = N3.frac (9448280240703852919705931300399588883738885505181029675521666238726168446698983136268893751562942166642389294293296367431640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_833ac19e0f6956af
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-38131105555 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G031082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-38131105555 : Int) * (1788782269532931467875001127756302873746177072535886662637978434332749792289877921097451523294310501867900705145720241086793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-68208245534472670350122759548219625195365316230586785858565430431355718323209660167430885476230895077669946454170390169380551799435115 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G031082P03AtanDown * q11EdgeS005G031082P03AtanH0) = N3.frac (-68208245534472670350122759548219625195365316230586785858565430431355718323209660167430885476230895077669946454170390169380551799435115) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G031082P03AtanDown) = N3.frac (38131105555) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-38131105555) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (38131105555 : Int) * (9448280240703852919705931300399588883738885505181029675521666238726168446698983136268893751562942166642389294293296367431640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (360273371171499423176501805975115137404452066256117341940904055038347357781789317280234136503926493982601346118099642915433952918701171875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G031082P03AtanDown) * q11EdgeS005G031082P03AtanP6) = N3.frac (360273371171499423176501805975115137404452066256117341940904055038347357781789317280234136503926493982601346118099642915433952918701171875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (360273371171499423176501805975115137404452066256117341940904055038347357781789317280234136503926493982601346118099642915433952918701171875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (360273371171499423176501805975115137404452066256117341940904055038347357781789317280234136503926493982601346118099642915433952918701171875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G031082P03AtanDown) * q11EdgeS005G031082P03AtanP6) / (13 : Rat)) = N3.frac (360273371171499423176501805975115137404452066256117341940904055038347357781789317280234136503926493982601346118099642915433952918701171875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-68208245534472670350122759548219625195365316230586785858565430431355718323209660167430885476230895077669946454170390169380551799435115 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (360273371171499423176501805975115137404452066256117341940904055038347357781789317280234136503926493982601346118099642915433952918701171875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-1071963218784097164412597680826164539656241106872911083306871501522779844148580690082707468097814788788200809311657220793381015187991449545185620677977635122495 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G031082P03AtanDown * q11EdgeS005G031082P03AtanH0) - (((-q11EdgeS005G031082P03AtanDown) * q11EdgeS005G031082P03AtanP6) / (13 : Rat))) = N3.frac (-1071963218784097164412597680826164539656241106872911083306871501522779844148580690082707468097814788788200809311657220793381015187991449545185620677977635122495) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-68208245534472670350122759548219625195365316230586785858565430431355718323209660167430885476230895077669946454170390169380551799435115 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (360273371171499423176501805975115137404452066256117341940904055038347357781789317280234136503926493982601346118099642915433952918701171875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-1071963218784097163913258788382466339133609603791401502864300937691801208218487669799558030212254795037796296117215100133495549468305344464394161932657810903745 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G031082P03AtanDown * q11EdgeS005G031082P03AtanH0) + (((-q11EdgeS005G031082P03AtanDown) * q11EdgeS005G031082P03AtanP6) / (13 : Rat))) = N3.frac (-1071963218784097163913258788382466339133609603791401502864300937691801208218487669799558030212254795037796296117215100133495549468305344464394161932657810903745) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-19065552777 : Int) * 1099511627776 - (-38131105555 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G031082P03AtanUp - q11EdgeS005G031082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-1071963218784097163913258788382466339133609603791401502864300937691801208218487669799558030212254795037796296117215100133495549468305344464394161932657810903745 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-1071963218755973331223462014369949529690402968542912382197032212593711063169222695804530761740590957355297296949036219311022797202640253651499453770333442708161 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G031082P03AtanDown * q11EdgeS005G031082P03AtanH0) + (((-q11EdgeS005G031082P03AtanDown) * q11EdgeS005G031082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G031082P03AtanUp - q11EdgeS005G031082P03AtanDown)) = N3.frac (-1071963218755973331223462014369949529690402968542912382197032212593711063169222695804530761740590957355297296949036219311022797202640253651499453770333442708161) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G031082P03AtanSeries.lo = N3.frac (-1071963218784097164412597680826164539656241106872911083306871501522779844148580690082707468097814788788200809311657220793381015187991449545185620677977635122495) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae2a0d3d28c3d187
  have hBridge53 : q11EdgeS005G031082P03AtanSeries.hi = N3.frac (-1071963218755973331223462014369949529690402968542912382197032212593711063169222695804530761740590957355297296949036219311022797202640253651499453770333442708161) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13c5363738ccbd42
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-1071963218784097164412597680826164539656241106872911083306871501522779844148580690082707468097814788788200809311657220793381015187991449545185620677977635122495 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-1071963218784097164412597680826164539656241106872911083306871501522779844148580690082707468097814788788200809311657220793381015187991449545185620677977635122495 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G031082P03AtanDown * q11EdgeS005G031082P03AtanH0) - (((-q11EdgeS005G031082P03AtanDown) * q11EdgeS005G031082P03AtanP6) / (13 : Rat))) = q11EdgeS005G031082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-1071963218755973331223462014369949529690402968542912382197032212593711063169222695804530761740590957355297296949036219311022797202640253651499453770333442708161 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-1071963218755973331223462014369949529690402968542912382197032212593711063169222695804530761740590957355297296949036219311022797202640253651499453770333442708161 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G031082P03AtanDown * q11EdgeS005G031082P03AtanH0) + (((-q11EdgeS005G031082P03AtanDown) * q11EdgeS005G031082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G031082P03AtanUp - q11EdgeS005G031082P03AtanDown)) = q11EdgeS005G031082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_b095e53b2e2f687e : q11EdgeS005G031082P03AtanShifted.lo = N3.frac (8977264227868449736397024032358348740881568082725670621564950185648062718332827386538315898024655799875641387964291196729342437318641104363394989461091643665563651098047357109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e53e55c6c8b863b5 : q11EdgeS005G031082P03AtanShifted.hi = N3.frac (8977264227881860225107455201637577590973013104583628860575298248277077830349493491298523067379494444437260947378191821731847477115477061613377052231262292257743779057507295051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P03AtanShifted_exact : atanS q11EdgeS005G031082P03AtanReduced = q11EdgeS005G031082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G031082P03AtanReduced q11EdgeS005G031082P03AtanRatio q11EdgeS005G031082P03AtanIndex q11EdgeS005G031082P03AtanSeries q11EdgeS005G031082P03AtanShifted
    q11EdgeS005G031082P03AtanIndex_exact q11EdgeS005G031082P03AtanRatio_exact q11EdgeS005G031082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G031082P03AtanSeries.lo = N3.frac (-1071963218784097164412597680826164539656241106872911083306871501522779844148580690082707468097814788788200809311657220793381015187991449545185620677977635122495) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae2a0d3d28c3d187
  have hBridge9 : q11EdgeS005G031082P03AtanSeries.hi = N3.frac (-1071963218755973331223462014369949529690402968542912382197032212593711063169222695804530761740590957355297296949036219311022797202640253651499453770333442708161) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13c5363738ccbd42
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-1071963218784097164412597680826164539656241106872911083306871501522779844148580690082707468097814788788200809311657220793381015187991449545185620677977635122495 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8977264227868449736397024032358348740881568082725670621564950185648062718332827386538315898024655799875641387964291196729342437318641104363394989461091643665563651098047357109 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G031082P03AtanSeries.lo) = N3.frac (8977264227868449736397024032358348740881568082725670621564950185648062718332827386538315898024655799875641387964291196729342437318641104363394989461091643665563651098047357109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-1071963218755973331223462014369949529690402968542912382197032212593711063169222695804530761740590957355297296949036219311022797202640253651499453770333442708161 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8977264227881860225107455201637577590973013104583628860575298248277077830349493491298523067379494444437260947378191821731847477115477061613377052231262292257743779057507295051 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G031082P03AtanSeries.hi) = N3.frac (8977264227881860225107455201637577590973013104583628860575298248277077830349493491298523067379494444437260947378191821731847477115477061613377052231262292257743779057507295051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G031082P03AtanShifted.lo = N3.frac (8977264227868449736397024032358348740881568082725670621564950185648062718332827386538315898024655799875641387964291196729342437318641104363394989461091643665563651098047357109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b095e53b2e2f687e
  have hBridge21 : q11EdgeS005G031082P03AtanShifted.hi = N3.frac (8977264227881860225107455201637577590973013104583628860575298248277077830349493491298523067379494444437260947378191821731847477115477061613377052231262292257743779057507295051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e53e55c6c8b863b5
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (8977264227868449736397024032358348740881568082725670621564950185648062718332827386538315898024655799875641387964291196729342437318641104363394989461091643665563651098047357109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8977264227868449736397024032358348740881568082725670621564950185648062718332827386538315898024655799875641387964291196729342437318641104363394989461091643665563651098047357109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G031082P03AtanSeries.lo) = q11EdgeS005G031082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (8977264227881860225107455201637577590973013104583628860575298248277077830349493491298523067379494444437260947378191821731847477115477061613377052231262292257743779057507295051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8977264227881860225107455201637577590973013104583628860575298248277077830349493491298523067379494444437260947378191821731847477115477061613377052231262292257743779057507295051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G031082P03AtanSeries.hi) = q11EdgeS005G031082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G031082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3367d1f926d96dc5 : q11EdgeS005G031082P03AtanPositive.lo = N3.frac (14184108750578636704865513426227820865956419709348297697312484078395539323835208161310082880320392907049415878619661272678381738344255033793726719747352651885741140674638717109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4cfbb537da5dfc63 : q11EdgeS005G031082P03AtanPositive.hi = N3.frac (14184108750592047193649669535473390571315236796153055538228631461506559362573011695908235223104755834273393888687972074060317623484353962743013878178078004242964860396730376011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P03AtanPositive_exact : atanP q11EdgeS005G031082P03AtanMagnitude = q11EdgeS005G031082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G031082P03AtanMagnitude q11EdgeS005G031082P03AtanReduced q11EdgeS005G031082P03AtanShifted q11EdgeS005G031082P03AtanPositive
    q11EdgeS005G031082P03AtanReduced_exact q11EdgeS005G031082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P03AtanMagnitude = N3.frac (75758715365090382441) (52817925591406250000) := by simp only [q11EdgeS005G031082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (52817925591406250000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 52817925591406250000 < (75758715365090382441 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G031082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G031082P03AtanShifted.lo = N3.frac (8977264227868449736397024032358348740881568082725670621564950185648062718332827386538315898024655799875641387964291196729342437318641104363394989461091643665563651098047357109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b095e53b2e2f687e
  have hBridge24 : q11EdgeS005G031082P03AtanShifted.hi = N3.frac (8977264227881860225107455201637577590973013104583628860575298248277077830349493491298523067379494444437260947378191821731847477115477061613377052231262292257743779057507295051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e53e55c6c8b863b5
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (8977264227881860225107455201637577590973013104583628860575298248277077830349493491298523067379494444437260947378191821731847477115477061613377052231262292257743779057507295051 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (14184108750578636704865513426227820865956419709348297697312484078395539323835208161310082880320392907049415878619661272678381738344255033793726719747352651885741140674638717109 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G031082P03AtanShifted.hi) = N3.frac (14184108750578636704865513426227820865956419709348297697312484078395539323835208161310082880320392907049415878619661272678381738344255033793726719747352651885741140674638717109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (8977264227868449736397024032358348740881568082725670621564950185648062718332827386538315898024655799875641387964291196729342437318641104363394989461091643665563651098047357109 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (14184108750592047193649669535473390571315236796153055538228631461506559362573011695908235223104755834273393888687972074060317623484353962743013878178078004242964860396730376011 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G031082P03AtanShifted.lo) = N3.frac (14184108750592047193649669535473390571315236796153055538228631461506559362573011695908235223104755834273393888687972074060317623484353962743013878178078004242964860396730376011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G031082P03AtanPositive.lo = N3.frac (14184108750578636704865513426227820865956419709348297697312484078395539323835208161310082880320392907049415878619661272678381738344255033793726719747352651885741140674638717109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3367d1f926d96dc5
  have hBridge46 : q11EdgeS005G031082P03AtanPositive.hi = N3.frac (14184108750592047193649669535473390571315236796153055538228631461506559362573011695908235223104755834273393888687972074060317623484353962743013878178078004242964860396730376011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4cfbb537da5dfc63
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (14184108750578636704865513426227820865956419709348297697312484078395539323835208161310082880320392907049415878619661272678381738344255033793726719747352651885741140674638717109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (14184108750578636704865513426227820865956419709348297697312484078395539323835208161310082880320392907049415878619661272678381738344255033793726719747352651885741140674638717109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G031082P03AtanShifted.hi) = q11EdgeS005G031082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (14184108750592047193649669535473390571315236796153055538228631461506559362573011695908235223104755834273393888687972074060317623484353962743013878178078004242964860396730376011 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (14184108750592047193649669535473390571315236796153055538228631461506559362573011695908235223104755834273393888687972074060317623484353962743013878178078004242964860396730376011 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G031082P03AtanShifted.lo) = q11EdgeS005G031082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G031082P03AtanValue_exact : atanI q11EdgeS005G031082P03AtanArgument = q11EdgeS005G031082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G031082P03AtanArgument q11EdgeS005G031082P03AtanMagnitude q11EdgeS005G031082P03AtanPositive q11EdgeS005G031082P03AtanValue
    q11EdgeS005G031082P03AtanMagnitude_exact q11EdgeS005G031082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P03AtanArgument = N3.frac (-75758715365090382441) (52817925591406250000) := by simp only [q11EdgeS005G031082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (52817925591406250000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-75758715365090382441 : Int) * 1 < (0 : Int) * 52817925591406250000 := by decide +kernel
  have hBridge8 : q11EdgeS005G031082P03AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G031082P03AtanPositive.lo = N3.frac (14184108750578636704865513426227820865956419709348297697312484078395539323835208161310082880320392907049415878619661272678381738344255033793726719747352651885741140674638717109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3367d1f926d96dc5
  have hBridge10 : q11EdgeS005G031082P03AtanPositive.hi = N3.frac (14184108750592047193649669535473390571315236796153055538228631461506559362573011695908235223104755834273393888687972074060317623484353962743013878178078004242964860396730376011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4cfbb537da5dfc63
  have hBridge11 : (-q11EdgeS005G031082P03AtanPositive.hi) = N3.frac (-14184108750592047193649669535473390571315236796153055538228631461506559362573011695908235223104755834273393888687972074060317623484353962743013878178078004242964860396730376011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (14184108750592047193649669535473390571315236796153055538228631461506559362573011695908235223104755834273393888687972074060317623484353962743013878178078004242964860396730376011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1057687704327 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-14184108750592047193649669535473390571315236796153055538228631461506559362573011695908235223104755834273393888687972074060317623484353962743013878178078004242964860396730376011 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13722958017344190717178223291848854744531221922847120423969453868858149155521436770913446688502058034435438317904698272184944086772785332365377582045990532822387123960848318464 rfl
  have hInt14 : (-14184108750592047193649669535473390571315236796153055538228631461506559362573011695908235223104755834273393888687972074060317623484353962743013878178078004242964860396730376011 : Int) * 1099511627776 < ((-1057687704327 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1022029975923980336296189697511065636628642173553864920258032098730885530383419761558243442379977241450730750747896067676075045338155420643340770480353659177612876039151681535 rfl
  have hBridge15 : (rdn (-q11EdgeS005G031082P03AtanPositive.hi)) = N3.frac (-1057687704327) 1099511627776 := root129_rdn_cert (-1057687704327 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G031082P03AtanPositive.lo) = N3.frac (-14184108750578636704865513426227820865956419709348297697312484078395539323835208161310082880320392907049415878619661272678381738344255033793726719747352651885741140674638717109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (14184108750578636704865513426227820865956419709348297697312484078395539323835208161310082880320392907049415878619661272678381738344255033793726719747352651885741140674638717109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-1057687704325 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-14184108750578636704865513426227820865956419709348297697312484078395539323835208161310082880320392907049415878619661272678381738344255033793726719747352651885741140674638717109 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13722958376415294458795040358034619629912942193658599406862301617626055262517396695304566828804309546786995431387459284781468133366737500377093132201857044656981350771029180415 rfl
  have hInt19 : (-14184108750578636704865513426227820865956419709348297697312484078395539323835208161310082880320392907049415878619661272678381738344255033793726719747352651885741140674638717109 : Int) * 1099511627776 ≤ (-1057687704325 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1022029616852876594679372631325300751246921902742385937365184349962979423387459837167123302077725729099173637265135055079550998744203252631625220324487147343018649228970819584 rfl
  have hBridge20 : (rup (-q11EdgeS005G031082P03AtanPositive.lo)) = N3.frac (-1057687704325) 1099511627776 := root129_rup_cert (-1057687704325 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G031082P03AtanValue.lo = N3.frac (-1057687704327) (1099511627776) := by simp only [q11EdgeS005G031082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G031082P03AtanValue.hi = N3.frac (-1057687704325) (1099511627776) := by simp only [q11EdgeS005G031082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1057687704327 : Int) * 1099511627776 = (-1057687704327 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G031082P03AtanPositive.hi)) = q11EdgeS005G031082P03AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1057687704325 : Int) * 1099511627776 = (-1057687704325 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G031082P03AtanPositive.lo)) = q11EdgeS005G031082P03AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G031082P03 : EV := ⟨⟨((197002205387 : Rat) / 549755813888), ((394004410785 : Rat) / 1099511627776)⟩, ⟨((-459811441715 : Rat) / 2199023255552), ((-57476430211 : Rat) / 274877906944)⟩, ⟨((-1057687704327 : Rat) / 1099511627776), ((-1057687704325 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G031082P03AtU_exact : edge q11EdgeS005G031082P03U q11EdgeS005G031082Y = q11EdgeS005G031082P03 := by
  refine q11Edge082_exact q11EdgeS005G031082P03U q11EdgeS005G031082Y q11EdgeS005G031082P03LogArgument q11EdgeS005G031082P03AtanArgument q11EdgeS005G031082P03LogValue q11EdgeS005G031082P03AtanValue q11EdgeS005G031082P03
    q11EdgeS005G031082P03LogArgument_exact q11EdgeS005G031082P03AtanArgument_exact q11EdgeS005G031082P03LogValue_exact q11EdgeS005G031082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P03U = N3.frac (-75758715365090382441) (113831416154012361250) := by simp only [q11EdgeS005G031082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G031082Y = N3.frac (42254340473125000) (91065132923209889) := by simp only [q11EdgeS005G031082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (113831416154012361250 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-75758715365090382441 : Int) * 1 < (0 : Int) * 113831416154012361250 := by decide +kernel
  have hBridge19 : q11EdgeS005G031082P03U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (91065132923209889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 91065132923209889 ≤ (42254340473125000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G031082P03LogValue.lo = N3.frac (-459811441715) (1099511627776) := by simp only [q11EdgeS005G031082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G031082P03LogValue.hi = N3.frac (-57476430211) (137438953472) := by simp only [q11EdgeS005G031082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-459811441715 : Int) * (2199023255552 : Int) = (-459811441715 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P03LogValue.lo) = N3.frac (-459811441715) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-57476430211 : Int) * (274877906944 : Int) = (-57476430211 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P03LogValue.hi) = N3.frac (-57476430211) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G031082P03AtanValue.lo = N3.frac (-1057687704327) (1099511627776) := by simp only [q11EdgeS005G031082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G031082P03AtanValue.hi = N3.frac (-1057687704325) (1099511627776) := by simp only [q11EdgeS005G031082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-57476430211 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-332354337155 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P03LogValue.hi) - (1 : Rat)) = N3.frac (-332354337155) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (113831416154012361250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6257948283377269641580642304000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-75758715365090382441 : Int) * (-332354337155 : Int) * (6257948283377269641580642304000 : Int) = (5035747525775785576568801179071 : Int) * 113831416154012361250 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P03LogValue.hi) - (1 : Rat))) = N3.frac (5035747525775785576568801179071) (6257948283377269641580642304000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (42254340473125000 : Int) * (-1057687704327 : Int) * (12515896566754539283161284608 : Int) = (-5586487046608878036213984375 : Int) * 91065132923209889 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G031082Y * q11EdgeS005G031082P03AtanValue.lo) = N3.frac (-5586487046608878036213984375) (12515896566754539283161284608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6257948283377269641580642304000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (6257948283377269641580642304000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((5035747525775785576568801179071 : Int) * 12515896566754539283161284608 + (-5586487046608878036213984375 : Int) * 6257948283377269641580642304000) * (6257948283377269641580642304000 : Int) = (2242504002471346558461808991571 : Int) * 6257948283377269641580642304000 * 12515896566754539283161284608 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P03AtanValue.lo)) = N3.frac (2242504002471346558461808991571) (6257948283377269641580642304000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-459811441715 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2658834697267 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P03LogValue.lo) - (1 : Rat)) = N3.frac (-2658834697267) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (113831416154012361250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (250317931335090785663225692160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-75758715365090382441 : Int) * (-2658834697267 : Int) * (250317931335090785663225692160000 : Int) = (201429901033076908377609487488747 : Int) * 113831416154012361250 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P03LogValue.lo) - (1 : Rat))) = N3.frac (201429901033076908377609487488747) (250317931335090785663225692160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (42254340473125000 : Int) * (-1057687704325 : Int) * (12515896566754539283161284608 : Int) = (-5586487046598314451095703125 : Int) * 91065132923209889 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G031082Y * q11EdgeS005G031082P03AtanValue.hi) = N3.frac (-5586487046598314451095703125) (12515896566754539283161284608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (250317931335090785663225692160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (250317931335090785663225692160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((201429901033076908377609487488747 : Int) * 12515896566754539283161284608 + (-5586487046598314451095703125 : Int) * 250317931335090785663225692160000) * (250317931335090785663225692160000 : Int) = (89700160101110619355695424988747 : Int) * 250317931335090785663225692160000 * 12515896566754539283161284608 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P03AtanValue.hi)) = N3.frac (89700160101110619355695424988747) (250317931335090785663225692160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6257948283377269641580642304000 : Nat) := by decide +kernel
  have hInt79 : (394004410774 : Int) * 6257948283377269641580642304000 ≤ (2242504002471346558461808991571 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (2242504002471346558461808991571 : Int) * 1099511627776 < ((394004410774 : Int)+1) * 6257948283377269641580642304000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P03AtanValue.lo))) = N3.frac (394004410774) 1099511627776 := root129_rdn_cert (394004410774 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (250317931335090785663225692160000 : Nat) := by decide +kernel
  have hInt83 : ((394004410785 : Int)-1) * 250317931335090785663225692160000 < (89700160101110619355695424988747 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (89700160101110619355695424988747 : Int) * 1099511627776 ≤ (394004410785 : Int) * 250317931335090785663225692160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P03AtanValue.hi))) = N3.frac (394004410785) 1099511627776 := root129_rup_cert (394004410785 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G031082P03.g.lo = N3.frac (197002205387) (549755813888) := by simp only [q11EdgeS005G031082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (394004410774 : Int) * 549755813888 = (197002205387 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P03AtanValue.lo))) = q11EdgeS005G031082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G031082P03.g.hi = N3.frac (394004410785) (1099511627776) := by simp only [q11EdgeS005G031082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (394004410785 : Int) * 1099511627776 = (394004410785 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P03AtanValue.hi))) = q11EdgeS005G031082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G031082P03.l.lo = N3.frac (-459811441715) (2199023255552) := by simp only [q11EdgeS005G031082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-459811441715 : Int) * 2199023255552 = (-459811441715 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P03LogValue.lo) = q11EdgeS005G031082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G031082P03.l.hi = N3.frac (-57476430211) (274877906944) := by simp only [q11EdgeS005G031082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-57476430211 : Int) * 274877906944 = (-57476430211 : Int) * 274877906944 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P03LogValue.hi) = q11EdgeS005G031082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G031082P03.a.lo = N3.frac (-1057687704327) (1099511627776) := by simp only [q11EdgeS005G031082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1057687704327 : Int) * 1099511627776 = (-1057687704327 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G031082P03AtanValue.lo = q11EdgeS005G031082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G031082P03.a.hi = N3.frac (-1057687704325) (1099511627776) := by simp only [q11EdgeS005G031082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1057687704325 : Int) * 1099511627776 = (-1057687704325 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G031082P03AtanValue.hi = q11EdgeS005G031082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G031082P03_exact : edge (q11EdgeS005G031082X - pinnedEdge 3) q11EdgeS005G031082Y = q11EdgeS005G031082P03 := by
  rw [q11EdgeS005G031082P03U_exact]
  exact q11EdgeS005G031082P03AtU_exact

end Li2Lean.P0.Q11Data
end
