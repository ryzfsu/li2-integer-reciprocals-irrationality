/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G024.Coordinates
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

def q11EdgeS005G024082F00U : Rat := ((25468269252829688911869 : Rat) / 36264348921754399405000)
def q11EdgeS005G024082F00LogArgument : Rat := ((1468399599637491350309248064794454365249073161 : Rat) / 1315103002718749470738998702472264354025000000)
def q11EdgeS005G024082F00AtanArgument : Rat := ((25468269252829688911869 : Rat) / 28631571051950000000000)
theorem q11EdgeS005G024082F00U_exact : q11EdgeS005G024082X + frequencyEdge 0 = q11EdgeS005G024082F00U := by
  have hBridge1 : q11EdgeS005G024082X = N3.frac (7336094791952489209369) (36264348921754399405000) := by simp only [q11EdgeS005G024082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((7336094791952489209369 : Int) * 2 + (1 : Int) * 36264348921754399405000) * (36264348921754399405000 : Int) = (25468269252829688911869 : Int) * 36264348921754399405000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G024082X + frequencyEdge 0) = N3.frac (25468269252829688911869) (36264348921754399405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G024082F00U = N3.frac (25468269252829688911869) (36264348921754399405000) := by simp only [q11EdgeS005G024082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (25468269252829688911869 : Int) * 36264348921754399405000 = (25468269252829688911869 : Int) * 36264348921754399405000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G024082X + frequencyEdge 0) = q11EdgeS005G024082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G024082F00LogArgument_exact : q11EdgeS005G024082F00U ^ 2 + q11EdgeS005G024082Y ^ 2 = q11EdgeS005G024082F00LogArgument := by
  have hBridge1 : q11EdgeS005G024082F00U = N3.frac (25468269252829688911869) (36264348921754399405000) := by simp only [q11EdgeS005G024082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (25468269252829688911869 : Int) * (25468269252829688911869 : Int) * (1315103002718749470738998702472264354025000000 : Int) = (648632738734630120710445564794454365249073161 : Int) * 36264348921754399405000 * 36264348921754399405000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082F00U * q11EdgeS005G024082F00U) = N3.frac (648632738734630120710445564794454365249073161) (1315103002718749470738998702472264354025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F00U ^ 2) = (q11EdgeS005G024082F00U * q11EdgeS005G024082F00U) := pow_two q11EdgeS005G024082F00U
  have hBridge8 : (q11EdgeS005G024082F00U ^ 2) = N3.frac (648632738734630120710445564794454365249073161) (1315103002718749470738998702472264354025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082Y = N3.frac (5726314210390000000) (7252869784350879881) := by simp only [q11EdgeS005G024082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (52604120108749978829559948098890574161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5726314210390000000 : Int) * (5726314210390000000 : Int) * (52604120108749978829559948098890574161 : Int) = (32790674436114449183952100000000000000 : Int) * 7252869784350879881 * 7252869784350879881 := by decide +kernel
  have hBridge14 : (q11EdgeS005G024082Y * q11EdgeS005G024082Y) = N3.frac (32790674436114449183952100000000000000) (52604120108749978829559948098890574161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G024082Y ^ 2) = (q11EdgeS005G024082Y * q11EdgeS005G024082Y) := pow_two q11EdgeS005G024082Y
  have hBridge16 : (q11EdgeS005G024082Y ^ 2) = N3.frac (32790674436114449183952100000000000000) (52604120108749978829559948098890574161) := hBridge15.trans hBridge14
  have hInt17 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (52604120108749978829559948098890574161 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((648632738734630120710445564794454365249073161 : Int) * 52604120108749978829559948098890574161 + (32790674436114449183952100000000000000 : Int) * 1315103002718749470738998702472264354025000000) * (1315103002718749470738998702472264354025000000 : Int) = (1468399599637491350309248064794454365249073161 : Int) * 1315103002718749470738998702472264354025000000 * 52604120108749978829559948098890574161 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G024082F00U ^ 2) + (q11EdgeS005G024082Y ^ 2)) = N3.frac (1468399599637491350309248064794454365249073161) (1315103002718749470738998702472264354025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G024082F00LogArgument = N3.frac (1468399599637491350309248064794454365249073161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1468399599637491350309248064794454365249073161 : Int) * 1315103002718749470738998702472264354025000000 = (1468399599637491350309248064794454365249073161 : Int) * 1315103002718749470738998702472264354025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G024082F00U ^ 2) + (q11EdgeS005G024082Y ^ 2)) = q11EdgeS005G024082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G024082F00AtanArgument_exact : q11EdgeS005G024082F00U / q11EdgeS005G024082Y = q11EdgeS005G024082F00AtanArgument := by
  have hBridge1 : q11EdgeS005G024082F00U = N3.frac (25468269252829688911869) (36264348921754399405000) := by simp only [q11EdgeS005G024082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082Y = N3.frac (5726314210390000000) (7252869784350879881) := by simp only [q11EdgeS005G024082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5726314210390000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (25468269252829688911869 : Int) * 7252869784350879881 * (28631571051950000000000 : Int) = (25468269252829688911869 : Int) * 36264348921754399405000 * (5726314210390000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082F00U / q11EdgeS005G024082Y) = N3.frac (25468269252829688911869) (28631571051950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G024082F00AtanArgument = N3.frac (25468269252829688911869) (28631571051950000000000) := by simp only [q11EdgeS005G024082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (25468269252829688911869 : Int) * 28631571051950000000000 = (25468269252829688911869 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G024082F00U / q11EdgeS005G024082Y) = q11EdgeS005G024082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G024082F00LogK : Int := 0
def q11EdgeS005G024082F00LogDown : Rat := ((306919387813 : Rat) / 274877906944)
def q11EdgeS005G024082F00LogUp : Rat := ((1227677551253 : Rat) / 1099511627776)
def q11EdgeS005G024082F00LogY : Rat := ((32041480869 : Rat) / 581797294757)
theorem q11EdgeS005G024082F00LogK_exact : logRed q11EdgeS005G024082F00LogArgument = q11EdgeS005G024082F00LogK := by
  have hBridge1 : q11EdgeS005G024082F00LogArgument = N3.frac (1468399599637491350309248064794454365249073161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1315103002718749470738998702472264354025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (100205215577413064257152050595536957363576441 : Int) * 1468399599637491350309248064794454365249073161 + (-111885759618275150656352587951598568345329497 : Int) * 1315103002718749470738998702472264354025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G024082F00LogArgument.num = (1468399599637491350309248064794454365249073161 : Int) ∧ q11EdgeS005G024082F00LogArgument.den = (1315103002718749470738998702472264354025000000 : Nat) := N3.canonical hInt2 (100205215577413064257152050595536957363576441) (-111885759618275150656352587951598568345329497) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 150 ≤ 1468399599637491350309248064794454365249073161 := by decide +kernel
  have hInt6 : (1468399599637491350309248064794454365249073161 : Nat) < 2 ^ (150 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1468399599637491350309248064794454365249073161 = 150 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 149 ≤ 1315103002718749470738998702472264354025000000 := by decide +kernel
  have hInt9 : (1315103002718749470738998702472264354025000000 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1315103002718749470738998702472264354025000000 = 149 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2630206005437498941477997404944528708050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1468399599637491350309248064794454365249073161 : Int) * 1 * (2630206005437498941477997404944528708050000000 : Int) = (1468399599637491350309248064794454365249073161 : Int) * 1315103002718749470738998702472264354025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082F00LogArgument / pow2z (1 : Int)) = N3.frac (1468399599637491350309248064794454365249073161) (2630206005437498941477997404944528708050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2630206005437498941477997404944528708050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1468399599637491350309248064794454365249073161 : Int) * 3 ≤ (4 : Int) * 2630206005437498941477997404944528708050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G024082F00LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (2630206005437498941477997404944528708050000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (1468399599637491350309248064794454365249073161 : Int) * 3 < (2 : Int) * 2630206005437498941477997404944528708050000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G024082F00LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (150 : Int) - 149 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G024082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G024082F00LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1468399599637491350309248064794454365249073161 : Int) - (Nat.log2 1315103002718749470738998702472264354025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G024082F00LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS005G024082F00LogDown_exact : rdn (q11EdgeS005G024082F00LogArgument / pow2z q11EdgeS005G024082F00LogK) = q11EdgeS005G024082F00LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G024082F00LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G024082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G024082F00LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F00LogArgument = N3.frac (1468399599637491350309248064794454365249073161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1468399599637491350309248064794454365249073161 : Int) * 1 * (1315103002718749470738998702472264354025000000 : Int) = (1468399599637491350309248064794454365249073161 : Int) * 1315103002718749470738998702472264354025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082F00LogArgument / pow2z q11EdgeS005G024082F00LogK) = N3.frac (1468399599637491350309248064794454365249073161) (1315103002718749470738998702472264354025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1315103002718749470738998702472264354025000000 : Nat) := by decide +kernel
  have hInt17 : (1227677551252 : Int) * 1315103002718749470738998702472264354025000000 ≤ (1468399599637491350309248064794454365249073161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1468399599637491350309248064794454365249073161 : Int) * 1099511627776 < ((1227677551252 : Int)+1) * 1315103002718749470738998702472264354025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G024082F00LogArgument / pow2z q11EdgeS005G024082F00LogK)) = N3.frac (1227677551252) 1099511627776 := root129_rdn_cert (1227677551252 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G024082F00LogDown = N3.frac (306919387813) (274877906944) := by simp only [q11EdgeS005G024082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1227677551252 : Int) * 274877906944 = (306919387813 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G024082F00LogArgument / pow2z q11EdgeS005G024082F00LogK)) = q11EdgeS005G024082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G024082F00LogUp_exact : rup (q11EdgeS005G024082F00LogArgument / pow2z q11EdgeS005G024082F00LogK) = q11EdgeS005G024082F00LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G024082F00LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G024082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G024082F00LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F00LogArgument = N3.frac (1468399599637491350309248064794454365249073161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1468399599637491350309248064794454365249073161 : Int) * 1 * (1315103002718749470738998702472264354025000000 : Int) = (1468399599637491350309248064794454365249073161 : Int) * 1315103002718749470738998702472264354025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082F00LogArgument / pow2z q11EdgeS005G024082F00LogK) = N3.frac (1468399599637491350309248064794454365249073161) (1315103002718749470738998702472264354025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1315103002718749470738998702472264354025000000 : Nat) := by decide +kernel
  have hInt17 : ((1227677551253 : Int)-1) * 1315103002718749470738998702472264354025000000 < (1468399599637491350309248064794454365249073161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1468399599637491350309248064794454365249073161 : Int) * 1099511627776 ≤ (1227677551253 : Int) * 1315103002718749470738998702472264354025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G024082F00LogArgument / pow2z q11EdgeS005G024082F00LogK)) = N3.frac (1227677551253) 1099511627776 := root129_rup_cert (1227677551253 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G024082F00LogUp = N3.frac (1227677551253) (1099511627776) := by simp only [q11EdgeS005G024082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1227677551253 : Int) * 1099511627776 = (1227677551253 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G024082F00LogArgument / pow2z q11EdgeS005G024082F00LogK)) = q11EdgeS005G024082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G024082F00LogY_exact : logCoordinate q11EdgeS005G024082F00LogDown = q11EdgeS005G024082F00LogY := by
  have hBridge1 : q11EdgeS005G024082F00LogDown = N3.frac (306919387813) (274877906944) := by simp only [q11EdgeS005G024082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((306919387813 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (32041480869 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G024082F00LogDown - (1 : Rat)) = N3.frac (32041480869) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((306919387813 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (581797294757 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G024082F00LogDown + (1 : Rat)) = N3.frac (581797294757) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (581797294757 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (581797294757 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (32041480869 : Int) * 274877906944 * (581797294757 : Int) = (32041480869 : Int) * 274877906944 * (581797294757 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G024082F00LogDown - (1 : Rat)) / (q11EdgeS005G024082F00LogDown + (1 : Rat))) = N3.frac (32041480869) (581797294757) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G024082F00LogDown = ((q11EdgeS005G024082F00LogDown - (1 : Rat)) / (q11EdgeS005G024082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G024082F00LogDown = N3.frac (32041480869) (581797294757) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G024082F00LogY = N3.frac (32041480869) (581797294757) := by simp only [q11EdgeS005G024082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (581797294757 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (581797294757 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (32041480869 : Int) * 581797294757 = (32041480869 : Int) * 581797294757 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G024082F00LogDown = q11EdgeS005G024082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G024082F00LogH0 : Rat := ((244635412545035079494619522284973751136460687746266533849281137816832203027849388690976572537852482840399253312022363124 : Rat) / 244387880451128079741957453341029989627478160846826099682339362212220864683890523687423033275992865053041927615380613695)
def q11EdgeS005G024082F00LogH1 : Rat := ((723315231932805140113452842038524224775123104091695014107560952860196223507056867322404321472567 : Rat) / 2165995372591389346615839641126332485814946361592290028669262043832572268661573545419485707452165)
def q11EdgeS005G024082F00LogH2 : Rat := ((427528391795819500597883362183041925024571535170552369799716222180687264 : Rat) / 2133009917325307961411410584097898416520119959159058272769014185184155695)
def q11EdgeS005G024082F00LogH3 : Rat := ((180470943127721435689507818297595684399083260225 : Rat) / 1260316074073094909277339822453556975879715768411)
def q11EdgeS005G024082F00LogH4 : Rat := ((3732608922518705373535988 : Rat) / 33510321126469790429215851)
def q11EdgeS005G024082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G024082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G024082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G024082F00LogP1 : Rat := ((1026656496278492995161 : Rat) / 338488092186563539689049)
def q11EdgeS005G024082F00LogP2 : Rat := ((1054023561350831301222632780065744769415921 : Rat) / 114574188552099537207030892950323361443610524401)
def q11EdgeS005G024082F00LogP3 : Rat := ((1082120136491423668971205734071758178801406855803625147849358281 : Rat) / 38781998496823781116571101529052698482183999257437423141254803366984649)
def q11EdgeS005G024082F00LogP4 : Rat := ((1110965667882689635972968715198017928754775445765429430661815311686312621307488278241 : Rat) / 13127244682372056646156603885614136277666341585407818355571285114136801628251960881330216408801)
def q11EdgeS005G024082F00LogP5 : Rat := ((1140580120074138037093214629769503860809001396605868738191727625269405483577052821895697662101235034591801 : Rat) / 4443416008202328722581044606200545265954148379033201812406170222040379357888918612498600605018052091873489593006920249)
def q11EdgeS005G024082F00LogP6 : Rat := ((1170983989800217391242977480500542781790973944352139535278060904274918867206785158793520075747085881744735466569994103503274961 : Rat) / 1504043407407642018064465935681589236447833517707822934416294002533822253504933368324944252867316120578123403152124112484551731716026601653201)
theorem q11EdgeS005G024082F00LogH6_exact : hsum (q11EdgeS005G024082F00LogY ^ 2) 6 0 = q11EdgeS005G024082F00LogH6 := by
  have hBridge1 : q11EdgeS005G024082F00LogY = N3.frac (32041480869) (581797294757) := by simp only [q11EdgeS005G024082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (581797294757 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (581797294757 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (338488092186563539689049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32041480869 : Int) * (32041480869 : Int) * (338488092186563539689049 : Int) = (1026656496278492995161 : Int) * 581797294757 * 581797294757 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogY) = N3.frac (1026656496278492995161) (338488092186563539689049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F00LogY ^ 2) = (q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogY) := pow_two q11EdgeS005G024082F00LogY
  have hBridge8 : (q11EdgeS005G024082F00LogY ^ 2) = N3.frac (1026656496278492995161) (338488092186563539689049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G024082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G024082F00LogH5_exact : hsum (q11EdgeS005G024082F00LogY ^ 2) 5 1 = q11EdgeS005G024082F00LogH5 := by
  have hBridge1 : q11EdgeS005G024082F00LogY = N3.frac (32041480869) (581797294757) := by simp only [q11EdgeS005G024082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (581797294757 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (581797294757 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (338488092186563539689049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32041480869 : Int) * (32041480869 : Int) * (338488092186563539689049 : Int) = (1026656496278492995161 : Int) * 581797294757 * 581797294757 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogY) = N3.frac (1026656496278492995161) (338488092186563539689049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F00LogY ^ 2) = (q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogY) := pow_two q11EdgeS005G024082F00LogY
  have hBridge8 : (q11EdgeS005G024082F00LogY ^ 2) = N3.frac (1026656496278492995161) (338488092186563539689049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (338488092186563539689049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1026656496278492995161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 338488092186563539689049 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082F00LogY ^ 2) * q11EdgeS005G024082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G024082F00LogY ^ 2) * q11EdgeS005G024082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G024082F00LogY ^ 2) * q11EdgeS005G024082F00LogH6)) = q11EdgeS005G024082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082F00LogY ^ 2) 5 0 q11EdgeS005G024082F00LogH6 q11EdgeS005G024082F00LogH5 q11EdgeS005G024082F00LogH6_exact hBridge32
theorem q11EdgeS005G024082F00LogH4_exact : hsum (q11EdgeS005G024082F00LogY ^ 2) 4 2 = q11EdgeS005G024082F00LogH4 := by
  have hBridge1 : q11EdgeS005G024082F00LogY = N3.frac (32041480869) (581797294757) := by simp only [q11EdgeS005G024082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (581797294757 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (581797294757 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (338488092186563539689049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32041480869 : Int) * (32041480869 : Int) * (338488092186563539689049 : Int) = (1026656496278492995161 : Int) * 581797294757 * 581797294757 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogY) = N3.frac (1026656496278492995161) (338488092186563539689049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F00LogY ^ 2) = (q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogY) := pow_two q11EdgeS005G024082F00LogY
  have hBridge8 : (q11EdgeS005G024082F00LogY ^ 2) = N3.frac (1026656496278492995161) (338488092186563539689049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F00LogH4 = N3.frac (3732608922518705373535988) (33510321126469790429215851) := by simp only [q11EdgeS005G024082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (338488092186563539689049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3723369014052198936579539 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1026656496278492995161 : Int) * (1 : Int) * (3723369014052198936579539 : Int) = (1026656496278492995161 : Int) * 338488092186563539689049 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082F00LogY ^ 2) * q11EdgeS005G024082F00LogH5) = N3.frac (1026656496278492995161) (3723369014052198936579539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3723369014052198936579539 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (33510321126469790429215851 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3723369014052198936579539 + (1026656496278492995161 : Int) * 9) * (33510321126469790429215851 : Int) = (3732608922518705373535988 : Int) * 9 * 3723369014052198936579539 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G024082F00LogY ^ 2) * q11EdgeS005G024082F00LogH5)) = N3.frac (3732608922518705373535988) (33510321126469790429215851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33510321126469790429215851 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (33510321126469790429215851 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3732608922518705373535988 : Int) * 33510321126469790429215851 = (3732608922518705373535988 : Int) * 33510321126469790429215851 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G024082F00LogY ^ 2) * q11EdgeS005G024082F00LogH5)) = q11EdgeS005G024082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082F00LogY ^ 2) 4 1 q11EdgeS005G024082F00LogH5 q11EdgeS005G024082F00LogH4 q11EdgeS005G024082F00LogH5_exact hBridge32
theorem q11EdgeS005G024082F00LogH3_exact : hsum (q11EdgeS005G024082F00LogY ^ 2) 3 3 = q11EdgeS005G024082F00LogH3 := by
  have hBridge1 : q11EdgeS005G024082F00LogY = N3.frac (32041480869) (581797294757) := by simp only [q11EdgeS005G024082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (581797294757 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (581797294757 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (338488092186563539689049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32041480869 : Int) * (32041480869 : Int) * (338488092186563539689049 : Int) = (1026656496278492995161 : Int) * 581797294757 * 581797294757 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogY) = N3.frac (1026656496278492995161) (338488092186563539689049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F00LogY ^ 2) = (q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogY) := pow_two q11EdgeS005G024082F00LogY
  have hBridge8 : (q11EdgeS005G024082F00LogY ^ 2) = N3.frac (1026656496278492995161) (338488092186563539689049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F00LogH3 = N3.frac (180470943127721435689507818297595684399083260225) (1260316074073094909277339822453556975879715768411) := by simp only [q11EdgeS005G024082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082F00LogH4 = N3.frac (3732608922518705373535988) (33510321126469790429215851) := by simp only [q11EdgeS005G024082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (338488092186563539689049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (33510321126469790429215851 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1260316074073094909277339822453556975879715768411 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1026656496278492995161 : Int) * (3732608922518705373535988 : Int) * (1260316074073094909277339822453556975879715768411 : Int) = (425789688707877221316415089944687844838150452 : Int) * 338488092186563539689049 * 33510321126469790429215851 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082F00LogY ^ 2) * q11EdgeS005G024082F00LogH4) = N3.frac (425789688707877221316415089944687844838150452) (1260316074073094909277339822453556975879715768411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1260316074073094909277339822453556975879715768411 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1260316074073094909277339822453556975879715768411 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1260316074073094909277339822453556975879715768411 + (425789688707877221316415089944687844838150452 : Int) * 7) * (1260316074073094909277339822453556975879715768411 : Int) = (180470943127721435689507818297595684399083260225 : Int) * 7 * 1260316074073094909277339822453556975879715768411 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G024082F00LogY ^ 2) * q11EdgeS005G024082F00LogH4)) = N3.frac (180470943127721435689507818297595684399083260225) (1260316074073094909277339822453556975879715768411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1260316074073094909277339822453556975879715768411 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1260316074073094909277339822453556975879715768411 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (180470943127721435689507818297595684399083260225 : Int) * 1260316074073094909277339822453556975879715768411 = (180470943127721435689507818297595684399083260225 : Int) * 1260316074073094909277339822453556975879715768411 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G024082F00LogY ^ 2) * q11EdgeS005G024082F00LogH4)) = q11EdgeS005G024082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082F00LogY ^ 2) 3 2 q11EdgeS005G024082F00LogH4 q11EdgeS005G024082F00LogH3 q11EdgeS005G024082F00LogH4_exact hBridge32
theorem q11EdgeS005G024082F00LogH2_exact : hsum (q11EdgeS005G024082F00LogY ^ 2) 2 4 = q11EdgeS005G024082F00LogH2 := by
  have hBridge1 : q11EdgeS005G024082F00LogY = N3.frac (32041480869) (581797294757) := by simp only [q11EdgeS005G024082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (581797294757 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (581797294757 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (338488092186563539689049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32041480869 : Int) * (32041480869 : Int) * (338488092186563539689049 : Int) = (1026656496278492995161 : Int) * 581797294757 * 581797294757 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogY) = N3.frac (1026656496278492995161) (338488092186563539689049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F00LogY ^ 2) = (q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogY) := pow_two q11EdgeS005G024082F00LogY
  have hBridge8 : (q11EdgeS005G024082F00LogY ^ 2) = N3.frac (1026656496278492995161) (338488092186563539689049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F00LogH2 = N3.frac (427528391795819500597883362183041925024571535170552369799716222180687264) (2133009917325307961411410584097898416520119959159058272769014185184155695) := by simp only [q11EdgeS005G024082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082F00LogH3 = N3.frac (180470943127721435689507818297595684399083260225) (1260316074073094909277339822453556975879715768411) := by simp only [q11EdgeS005G024082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (338488092186563539689049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1260316074073094909277339822453556975879715768411 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (426601983465061592282282116819579683304023991831811654553802837036831139 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1026656496278492995161 : Int) * (180470943127721435689507818297595684399083260225 : Int) * (426601983465061592282282116819579683304023991831811654553802837036831139 : Int) = (185281666151581663120249072692448344109508667748143049182677028771225 : Int) * 338488092186563539689049 * 1260316074073094909277339822453556975879715768411 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082F00LogY ^ 2) * q11EdgeS005G024082F00LogH3) = N3.frac (185281666151581663120249072692448344109508667748143049182677028771225) (426601983465061592282282116819579683304023991831811654553802837036831139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (426601983465061592282282116819579683304023991831811654553802837036831139 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2133009917325307961411410584097898416520119959159058272769014185184155695 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 426601983465061592282282116819579683304023991831811654553802837036831139 + (185281666151581663120249072692448344109508667748143049182677028771225 : Int) * 5) * (2133009917325307961411410584097898416520119959159058272769014185184155695 : Int) = (427528391795819500597883362183041925024571535170552369799716222180687264 : Int) * 5 * 426601983465061592282282116819579683304023991831811654553802837036831139 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G024082F00LogY ^ 2) * q11EdgeS005G024082F00LogH3)) = N3.frac (427528391795819500597883362183041925024571535170552369799716222180687264) (2133009917325307961411410584097898416520119959159058272769014185184155695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2133009917325307961411410584097898416520119959159058272769014185184155695 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2133009917325307961411410584097898416520119959159058272769014185184155695 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (427528391795819500597883362183041925024571535170552369799716222180687264 : Int) * 2133009917325307961411410584097898416520119959159058272769014185184155695 = (427528391795819500597883362183041925024571535170552369799716222180687264 : Int) * 2133009917325307961411410584097898416520119959159058272769014185184155695 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G024082F00LogY ^ 2) * q11EdgeS005G024082F00LogH3)) = q11EdgeS005G024082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082F00LogY ^ 2) 2 3 q11EdgeS005G024082F00LogH3 q11EdgeS005G024082F00LogH2 q11EdgeS005G024082F00LogH3_exact hBridge32
theorem q11EdgeS005G024082F00LogH1_exact : hsum (q11EdgeS005G024082F00LogY ^ 2) 1 5 = q11EdgeS005G024082F00LogH1 := by
  have hBridge1 : q11EdgeS005G024082F00LogY = N3.frac (32041480869) (581797294757) := by simp only [q11EdgeS005G024082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (581797294757 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (581797294757 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (338488092186563539689049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32041480869 : Int) * (32041480869 : Int) * (338488092186563539689049 : Int) = (1026656496278492995161 : Int) * 581797294757 * 581797294757 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogY) = N3.frac (1026656496278492995161) (338488092186563539689049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F00LogY ^ 2) = (q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogY) := pow_two q11EdgeS005G024082F00LogY
  have hBridge8 : (q11EdgeS005G024082F00LogY ^ 2) = N3.frac (1026656496278492995161) (338488092186563539689049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F00LogH1 = N3.frac (723315231932805140113452842038524224775123104091695014107560952860196223507056867322404321472567) (2165995372591389346615839641126332485814946361592290028669262043832572268661573545419485707452165) := by simp only [q11EdgeS005G024082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082F00LogH2 = N3.frac (427528391795819500597883362183041925024571535170552369799716222180687264) (2133009917325307961411410584097898416520119959159058272769014185184155695) := by simp only [q11EdgeS005G024082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (338488092186563539689049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2133009917325307961411410584097898416520119959159058272769014185184155695 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (721998457530463115538613213708777495271648787197430009556420681277524089553857848473161902484055 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1026656496278492995161 : Int) * (427528391795819500597883362183041925024571535170552369799716222180687264 : Int) * (721998457530463115538613213708777495271648787197430009556420681277524089553857848473161902484055 : Int) = (438924800780674858279876109915576501158105631421668183713423860890711317733006283080806329504 : Int) * 338488092186563539689049 * 2133009917325307961411410584097898416520119959159058272769014185184155695 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082F00LogY ^ 2) * q11EdgeS005G024082F00LogH2) = N3.frac (438924800780674858279876109915576501158105631421668183713423860890711317733006283080806329504) (721998457530463115538613213708777495271648787197430009556420681277524089553857848473161902484055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (721998457530463115538613213708777495271648787197430009556420681277524089553857848473161902484055 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2165995372591389346615839641126332485814946361592290028669262043832572268661573545419485707452165 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 721998457530463115538613213708777495271648787197430009556420681277524089553857848473161902484055 + (438924800780674858279876109915576501158105631421668183713423860890711317733006283080806329504 : Int) * 3) * (2165995372591389346615839641126332485814946361592290028669262043832572268661573545419485707452165 : Int) = (723315231932805140113452842038524224775123104091695014107560952860196223507056867322404321472567 : Int) * 3 * 721998457530463115538613213708777495271648787197430009556420681277524089553857848473161902484055 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G024082F00LogY ^ 2) * q11EdgeS005G024082F00LogH2)) = N3.frac (723315231932805140113452842038524224775123104091695014107560952860196223507056867322404321472567) (2165995372591389346615839641126332485814946361592290028669262043832572268661573545419485707452165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2165995372591389346615839641126332485814946361592290028669262043832572268661573545419485707452165 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2165995372591389346615839641126332485814946361592290028669262043832572268661573545419485707452165 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (723315231932805140113452842038524224775123104091695014107560952860196223507056867322404321472567 : Int) * 2165995372591389346615839641126332485814946361592290028669262043832572268661573545419485707452165 = (723315231932805140113452842038524224775123104091695014107560952860196223507056867322404321472567 : Int) * 2165995372591389346615839641126332485814946361592290028669262043832572268661573545419485707452165 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G024082F00LogY ^ 2) * q11EdgeS005G024082F00LogH2)) = q11EdgeS005G024082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082F00LogY ^ 2) 1 4 q11EdgeS005G024082F00LogH2 q11EdgeS005G024082F00LogH1 q11EdgeS005G024082F00LogH2_exact hBridge32
theorem q11EdgeS005G024082F00LogH0_exact : hsum (q11EdgeS005G024082F00LogY ^ 2) 0 6 = q11EdgeS005G024082F00LogH0 := by
  have hBridge1 : q11EdgeS005G024082F00LogY = N3.frac (32041480869) (581797294757) := by simp only [q11EdgeS005G024082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (581797294757 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (581797294757 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (338488092186563539689049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32041480869 : Int) * (32041480869 : Int) * (338488092186563539689049 : Int) = (1026656496278492995161 : Int) * 581797294757 * 581797294757 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogY) = N3.frac (1026656496278492995161) (338488092186563539689049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F00LogY ^ 2) = (q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogY) := pow_two q11EdgeS005G024082F00LogY
  have hBridge8 : (q11EdgeS005G024082F00LogY ^ 2) = N3.frac (1026656496278492995161) (338488092186563539689049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F00LogH0 = N3.frac (244635412545035079494619522284973751136460687746266533849281137816832203027849388690976572537852482840399253312022363124) (244387880451128079741957453341029989627478160846826099682339362212220864683890523687423033275992865053041927615380613695) := by simp only [q11EdgeS005G024082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082F00LogH1 = N3.frac (723315231932805140113452842038524224775123104091695014107560952860196223507056867322404321472567) (2165995372591389346615839641126332485814946361592290028669262043832572268661573545419485707452165) := by simp only [q11EdgeS005G024082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (338488092186563539689049 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2165995372591389346615839641126332485814946361592290028669262043832572268661573545419485707452165 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (244387880451128079741957453341029989627478160846826099682339362212220864683890523687423033275992865053041927615380613695 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1026656496278492995161 : Int) * (723315231932805140113452842038524224775123104091695014107560952860196223507056867322404321472567 : Int) * (244387880451128079741957453341029989627478160846826099682339362212220864683890523687423033275992865053041927615380613695 : Int) = (247532093906999752662068943943761508982526899440434166941775604611338343958865003553539261859617787357325696641749429 : Int) * 338488092186563539689049 * 2165995372591389346615839641126332485814946361592290028669262043832572268661573545419485707452165 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082F00LogY ^ 2) * q11EdgeS005G024082F00LogH1) = N3.frac (247532093906999752662068943943761508982526899440434166941775604611338343958865003553539261859617787357325696641749429) (244387880451128079741957453341029989627478160846826099682339362212220864683890523687423033275992865053041927615380613695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (244387880451128079741957453341029989627478160846826099682339362212220864683890523687423033275992865053041927615380613695 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (244387880451128079741957453341029989627478160846826099682339362212220864683890523687423033275992865053041927615380613695 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 244387880451128079741957453341029989627478160846826099682339362212220864683890523687423033275992865053041927615380613695 + (247532093906999752662068943943761508982526899440434166941775604611338343958865003553539261859617787357325696641749429 : Int) * 1) * (244387880451128079741957453341029989627478160846826099682339362212220864683890523687423033275992865053041927615380613695 : Int) = (244635412545035079494619522284973751136460687746266533849281137816832203027849388690976572537852482840399253312022363124 : Int) * 1 * 244387880451128079741957453341029989627478160846826099682339362212220864683890523687423033275992865053041927615380613695 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G024082F00LogY ^ 2) * q11EdgeS005G024082F00LogH1)) = N3.frac (244635412545035079494619522284973751136460687746266533849281137816832203027849388690976572537852482840399253312022363124) (244387880451128079741957453341029989627478160846826099682339362212220864683890523687423033275992865053041927615380613695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (244387880451128079741957453341029989627478160846826099682339362212220864683890523687423033275992865053041927615380613695 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (244387880451128079741957453341029989627478160846826099682339362212220864683890523687423033275992865053041927615380613695 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (244635412545035079494619522284973751136460687746266533849281137816832203027849388690976572537852482840399253312022363124 : Int) * 244387880451128079741957453341029989627478160846826099682339362212220864683890523687423033275992865053041927615380613695 = (244635412545035079494619522284973751136460687746266533849281137816832203027849388690976572537852482840399253312022363124 : Int) * 244387880451128079741957453341029989627478160846826099682339362212220864683890523687423033275992865053041927615380613695 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G024082F00LogY ^ 2) * q11EdgeS005G024082F00LogH1)) = q11EdgeS005G024082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082F00LogY ^ 2) 0 5 q11EdgeS005G024082F00LogH1 q11EdgeS005G024082F00LogH0 q11EdgeS005G024082F00LogH1_exact hBridge32
theorem q11EdgeS005G024082F00LogP0_exact : (q11EdgeS005G024082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G024082F00LogP0 := by
  have hBridge1 : q11EdgeS005G024082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G024082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G024082F00LogP1_exact : (q11EdgeS005G024082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G024082F00LogP1 := by
  have hBridge1 : q11EdgeS005G024082F00LogP1 = N3.frac (1026656496278492995161) (338488092186563539689049) := by simp only [q11EdgeS005G024082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082F00LogY = N3.frac (32041480869) (581797294757) := by simp only [q11EdgeS005G024082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (581797294757 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (581797294757 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (338488092186563539689049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (32041480869 : Int) * (32041480869 : Int) * (338488092186563539689049 : Int) = (1026656496278492995161 : Int) * 581797294757 * 581797294757 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogY) = N3.frac (1026656496278492995161) (338488092186563539689049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F00LogY ^ 2) = (q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogY) := pow_two q11EdgeS005G024082F00LogY
  have hBridge10 : (q11EdgeS005G024082F00LogY ^ 2) = N3.frac (1026656496278492995161) (338488092186563539689049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (338488092186563539689049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (338488092186563539689049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1026656496278492995161 : Int) * (338488092186563539689049 : Int) = (1026656496278492995161 : Int) * 1 * 338488092186563539689049 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082F00LogP0 * (q11EdgeS005G024082F00LogY ^ 2)) = N3.frac (1026656496278492995161) (338488092186563539689049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (338488092186563539689049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (338488092186563539689049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1026656496278492995161 : Int) * 338488092186563539689049 = (1026656496278492995161 : Int) * 338488092186563539689049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082F00LogP0 * (q11EdgeS005G024082F00LogY ^ 2)) = q11EdgeS005G024082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F00LogY ^ 2) 0 q11EdgeS005G024082F00LogP0 q11EdgeS005G024082F00LogP1 q11EdgeS005G024082F00LogP0_exact hBridge19
theorem q11EdgeS005G024082F00LogP2_exact : (q11EdgeS005G024082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G024082F00LogP2 := by
  have hBridge1 : q11EdgeS005G024082F00LogP2 = N3.frac (1054023561350831301222632780065744769415921) (114574188552099537207030892950323361443610524401) := by simp only [q11EdgeS005G024082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082F00LogP1 = N3.frac (1026656496278492995161) (338488092186563539689049) := by simp only [q11EdgeS005G024082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082F00LogY = N3.frac (32041480869) (581797294757) := by simp only [q11EdgeS005G024082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (581797294757 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (581797294757 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (338488092186563539689049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (32041480869 : Int) * (32041480869 : Int) * (338488092186563539689049 : Int) = (1026656496278492995161 : Int) * 581797294757 * 581797294757 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogY) = N3.frac (1026656496278492995161) (338488092186563539689049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F00LogY ^ 2) = (q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogY) := pow_two q11EdgeS005G024082F00LogY
  have hBridge10 : (q11EdgeS005G024082F00LogY ^ 2) = N3.frac (1026656496278492995161) (338488092186563539689049) := hBridge9.trans hBridge8
  have hInt11 : (338488092186563539689049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (338488092186563539689049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (114574188552099537207030892950323361443610524401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1026656496278492995161 : Int) * (1026656496278492995161 : Int) * (114574188552099537207030892950323361443610524401 : Int) = (1054023561350831301222632780065744769415921 : Int) * 338488092186563539689049 * 338488092186563539689049 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082F00LogP1 * (q11EdgeS005G024082F00LogY ^ 2)) = N3.frac (1054023561350831301222632780065744769415921) (114574188552099537207030892950323361443610524401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (114574188552099537207030892950323361443610524401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (114574188552099537207030892950323361443610524401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1054023561350831301222632780065744769415921 : Int) * 114574188552099537207030892950323361443610524401 = (1054023561350831301222632780065744769415921 : Int) * 114574188552099537207030892950323361443610524401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082F00LogP1 * (q11EdgeS005G024082F00LogY ^ 2)) = q11EdgeS005G024082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F00LogY ^ 2) 1 q11EdgeS005G024082F00LogP1 q11EdgeS005G024082F00LogP2 q11EdgeS005G024082F00LogP1_exact hBridge19
theorem q11EdgeS005G024082F00LogP3_exact : (q11EdgeS005G024082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G024082F00LogP3 := by
  have hBridge1 : q11EdgeS005G024082F00LogP3 = N3.frac (1082120136491423668971205734071758178801406855803625147849358281) (38781998496823781116571101529052698482183999257437423141254803366984649) := by simp only [q11EdgeS005G024082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082F00LogP2 = N3.frac (1054023561350831301222632780065744769415921) (114574188552099537207030892950323361443610524401) := by simp only [q11EdgeS005G024082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082F00LogY = N3.frac (32041480869) (581797294757) := by simp only [q11EdgeS005G024082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (581797294757 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (581797294757 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (338488092186563539689049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (32041480869 : Int) * (32041480869 : Int) * (338488092186563539689049 : Int) = (1026656496278492995161 : Int) * 581797294757 * 581797294757 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogY) = N3.frac (1026656496278492995161) (338488092186563539689049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F00LogY ^ 2) = (q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogY) := pow_two q11EdgeS005G024082F00LogY
  have hBridge10 : (q11EdgeS005G024082F00LogY ^ 2) = N3.frac (1026656496278492995161) (338488092186563539689049) := hBridge9.trans hBridge8
  have hInt11 : (114574188552099537207030892950323361443610524401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (338488092186563539689049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (38781998496823781116571101529052698482183999257437423141254803366984649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1054023561350831301222632780065744769415921 : Int) * (1026656496278492995161 : Int) * (38781998496823781116571101529052698482183999257437423141254803366984649 : Int) = (1082120136491423668971205734071758178801406855803625147849358281 : Int) * 114574188552099537207030892950323361443610524401 * 338488092186563539689049 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082F00LogP2 * (q11EdgeS005G024082F00LogY ^ 2)) = N3.frac (1082120136491423668971205734071758178801406855803625147849358281) (38781998496823781116571101529052698482183999257437423141254803366984649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38781998496823781116571101529052698482183999257437423141254803366984649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (38781998496823781116571101529052698482183999257437423141254803366984649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1082120136491423668971205734071758178801406855803625147849358281 : Int) * 38781998496823781116571101529052698482183999257437423141254803366984649 = (1082120136491423668971205734071758178801406855803625147849358281 : Int) * 38781998496823781116571101529052698482183999257437423141254803366984649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082F00LogP2 * (q11EdgeS005G024082F00LogY ^ 2)) = q11EdgeS005G024082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F00LogY ^ 2) 2 q11EdgeS005G024082F00LogP2 q11EdgeS005G024082F00LogP3 q11EdgeS005G024082F00LogP2_exact hBridge19
theorem q11EdgeS005G024082F00LogP4_exact : (q11EdgeS005G024082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G024082F00LogP4 := by
  have hBridge1 : q11EdgeS005G024082F00LogP4 = N3.frac (1110965667882689635972968715198017928754775445765429430661815311686312621307488278241) (13127244682372056646156603885614136277666341585407818355571285114136801628251960881330216408801) := by simp only [q11EdgeS005G024082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082F00LogP3 = N3.frac (1082120136491423668971205734071758178801406855803625147849358281) (38781998496823781116571101529052698482183999257437423141254803366984649) := by simp only [q11EdgeS005G024082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082F00LogY = N3.frac (32041480869) (581797294757) := by simp only [q11EdgeS005G024082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (581797294757 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (581797294757 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (338488092186563539689049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (32041480869 : Int) * (32041480869 : Int) * (338488092186563539689049 : Int) = (1026656496278492995161 : Int) * 581797294757 * 581797294757 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogY) = N3.frac (1026656496278492995161) (338488092186563539689049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F00LogY ^ 2) = (q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogY) := pow_two q11EdgeS005G024082F00LogY
  have hBridge10 : (q11EdgeS005G024082F00LogY ^ 2) = N3.frac (1026656496278492995161) (338488092186563539689049) := hBridge9.trans hBridge8
  have hInt11 : (38781998496823781116571101529052698482183999257437423141254803366984649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (338488092186563539689049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13127244682372056646156603885614136277666341585407818355571285114136801628251960881330216408801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1082120136491423668971205734071758178801406855803625147849358281 : Int) * (1026656496278492995161 : Int) * (13127244682372056646156603885614136277666341585407818355571285114136801628251960881330216408801 : Int) = (1110965667882689635972968715198017928754775445765429430661815311686312621307488278241 : Int) * 38781998496823781116571101529052698482183999257437423141254803366984649 * 338488092186563539689049 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082F00LogP3 * (q11EdgeS005G024082F00LogY ^ 2)) = N3.frac (1110965667882689635972968715198017928754775445765429430661815311686312621307488278241) (13127244682372056646156603885614136277666341585407818355571285114136801628251960881330216408801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13127244682372056646156603885614136277666341585407818355571285114136801628251960881330216408801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13127244682372056646156603885614136277666341585407818355571285114136801628251960881330216408801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1110965667882689635972968715198017928754775445765429430661815311686312621307488278241 : Int) * 13127244682372056646156603885614136277666341585407818355571285114136801628251960881330216408801 = (1110965667882689635972968715198017928754775445765429430661815311686312621307488278241 : Int) * 13127244682372056646156603885614136277666341585407818355571285114136801628251960881330216408801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082F00LogP3 * (q11EdgeS005G024082F00LogY ^ 2)) = q11EdgeS005G024082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F00LogY ^ 2) 3 q11EdgeS005G024082F00LogP3 q11EdgeS005G024082F00LogP4 q11EdgeS005G024082F00LogP3_exact hBridge19
theorem q11EdgeS005G024082F00LogP5_exact : (q11EdgeS005G024082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G024082F00LogP5 := by
  have hBridge1 : q11EdgeS005G024082F00LogP5 = N3.frac (1140580120074138037093214629769503860809001396605868738191727625269405483577052821895697662101235034591801) (4443416008202328722581044606200545265954148379033201812406170222040379357888918612498600605018052091873489593006920249) := by simp only [q11EdgeS005G024082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082F00LogP4 = N3.frac (1110965667882689635972968715198017928754775445765429430661815311686312621307488278241) (13127244682372056646156603885614136277666341585407818355571285114136801628251960881330216408801) := by simp only [q11EdgeS005G024082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082F00LogY = N3.frac (32041480869) (581797294757) := by simp only [q11EdgeS005G024082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (581797294757 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (581797294757 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (338488092186563539689049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (32041480869 : Int) * (32041480869 : Int) * (338488092186563539689049 : Int) = (1026656496278492995161 : Int) * 581797294757 * 581797294757 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogY) = N3.frac (1026656496278492995161) (338488092186563539689049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F00LogY ^ 2) = (q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogY) := pow_two q11EdgeS005G024082F00LogY
  have hBridge10 : (q11EdgeS005G024082F00LogY ^ 2) = N3.frac (1026656496278492995161) (338488092186563539689049) := hBridge9.trans hBridge8
  have hInt11 : (13127244682372056646156603885614136277666341585407818355571285114136801628251960881330216408801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (338488092186563539689049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4443416008202328722581044606200545265954148379033201812406170222040379357888918612498600605018052091873489593006920249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1110965667882689635972968715198017928754775445765429430661815311686312621307488278241 : Int) * (1026656496278492995161 : Int) * (4443416008202328722581044606200545265954148379033201812406170222040379357888918612498600605018052091873489593006920249 : Int) = (1140580120074138037093214629769503860809001396605868738191727625269405483577052821895697662101235034591801 : Int) * 13127244682372056646156603885614136277666341585407818355571285114136801628251960881330216408801 * 338488092186563539689049 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082F00LogP4 * (q11EdgeS005G024082F00LogY ^ 2)) = N3.frac (1140580120074138037093214629769503860809001396605868738191727625269405483577052821895697662101235034591801) (4443416008202328722581044606200545265954148379033201812406170222040379357888918612498600605018052091873489593006920249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4443416008202328722581044606200545265954148379033201812406170222040379357888918612498600605018052091873489593006920249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4443416008202328722581044606200545265954148379033201812406170222040379357888918612498600605018052091873489593006920249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1140580120074138037093214629769503860809001396605868738191727625269405483577052821895697662101235034591801 : Int) * 4443416008202328722581044606200545265954148379033201812406170222040379357888918612498600605018052091873489593006920249 = (1140580120074138037093214629769503860809001396605868738191727625269405483577052821895697662101235034591801 : Int) * 4443416008202328722581044606200545265954148379033201812406170222040379357888918612498600605018052091873489593006920249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082F00LogP4 * (q11EdgeS005G024082F00LogY ^ 2)) = q11EdgeS005G024082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F00LogY ^ 2) 4 q11EdgeS005G024082F00LogP4 q11EdgeS005G024082F00LogP5 q11EdgeS005G024082F00LogP4_exact hBridge19
theorem q11EdgeS005G024082F00LogP6_exact : (q11EdgeS005G024082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G024082F00LogP6 := by
  have hBridge1 : q11EdgeS005G024082F00LogP6 = N3.frac (1170983989800217391242977480500542781790973944352139535278060904274918867206785158793520075747085881744735466569994103503274961) (1504043407407642018064465935681589236447833517707822934416294002533822253504933368324944252867316120578123403152124112484551731716026601653201) := by simp only [q11EdgeS005G024082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082F00LogP5 = N3.frac (1140580120074138037093214629769503860809001396605868738191727625269405483577052821895697662101235034591801) (4443416008202328722581044606200545265954148379033201812406170222040379357888918612498600605018052091873489593006920249) := by simp only [q11EdgeS005G024082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082F00LogY = N3.frac (32041480869) (581797294757) := by simp only [q11EdgeS005G024082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (581797294757 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (581797294757 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (338488092186563539689049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (32041480869 : Int) * (32041480869 : Int) * (338488092186563539689049 : Int) = (1026656496278492995161 : Int) * 581797294757 * 581797294757 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogY) = N3.frac (1026656496278492995161) (338488092186563539689049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F00LogY ^ 2) = (q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogY) := pow_two q11EdgeS005G024082F00LogY
  have hBridge10 : (q11EdgeS005G024082F00LogY ^ 2) = N3.frac (1026656496278492995161) (338488092186563539689049) := hBridge9.trans hBridge8
  have hInt11 : (4443416008202328722581044606200545265954148379033201812406170222040379357888918612498600605018052091873489593006920249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (338488092186563539689049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1504043407407642018064465935681589236447833517707822934416294002533822253504933368324944252867316120578123403152124112484551731716026601653201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1140580120074138037093214629769503860809001396605868738191727625269405483577052821895697662101235034591801 : Int) * (1026656496278492995161 : Int) * (1504043407407642018064465935681589236447833517707822934416294002533822253504933368324944252867316120578123403152124112484551731716026601653201 : Int) = (1170983989800217391242977480500542781790973944352139535278060904274918867206785158793520075747085881744735466569994103503274961 : Int) * 4443416008202328722581044606200545265954148379033201812406170222040379357888918612498600605018052091873489593006920249 * 338488092186563539689049 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082F00LogP5 * (q11EdgeS005G024082F00LogY ^ 2)) = N3.frac (1170983989800217391242977480500542781790973944352139535278060904274918867206785158793520075747085881744735466569994103503274961) (1504043407407642018064465935681589236447833517707822934416294002533822253504933368324944252867316120578123403152124112484551731716026601653201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1504043407407642018064465935681589236447833517707822934416294002533822253504933368324944252867316120578123403152124112484551731716026601653201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1504043407407642018064465935681589236447833517707822934416294002533822253504933368324944252867316120578123403152124112484551731716026601653201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1170983989800217391242977480500542781790973944352139535278060904274918867206785158793520075747085881744735466569994103503274961 : Int) * 1504043407407642018064465935681589236447833517707822934416294002533822253504933368324944252867316120578123403152124112484551731716026601653201 = (1170983989800217391242977480500542781790973944352139535278060904274918867206785158793520075747085881744735466569994103503274961 : Int) * 1504043407407642018064465935681589236447833517707822934416294002533822253504933368324944252867316120578123403152124112484551731716026601653201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082F00LogP5 * (q11EdgeS005G024082F00LogY ^ 2)) = q11EdgeS005G024082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F00LogY ^ 2) 5 q11EdgeS005G024082F00LogP5 q11EdgeS005G024082F00LogP6 q11EdgeS005G024082F00LogP5_exact hBridge19
def q11EdgeS005G024082F00LogPositive : QI := ⟨((15153759025 : Rat) / 137438953472), ((60615036101 : Rat) / 549755813888)⟩
theorem q11EdgeS005G024082F00LogPositive_exact : logPos q11EdgeS005G024082F00LogArgument q11EdgeS005G024082F00LogK = q11EdgeS005G024082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G024082F00LogArgument q11EdgeS005G024082F00LogK q11EdgeS005G024082F00LogDown q11EdgeS005G024082F00LogUp q11EdgeS005G024082F00LogY q11EdgeS005G024082F00LogH0 q11EdgeS005G024082F00LogP6 q11EdgeS005G024082F00LogPositive
    q11EdgeS005G024082F00LogDown_exact q11EdgeS005G024082F00LogUp_exact q11EdgeS005G024082F00LogY_exact q11EdgeS005G024082F00LogH0_exact q11EdgeS005G024082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082F00LogDown = N3.frac (306919387813) (274877906944) := by simp only [q11EdgeS005G024082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G024082F00LogUp = N3.frac (1227677551253) (1099511627776) := by simp only [q11EdgeS005G024082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G024082F00LogY = N3.frac (32041480869) (581797294757) := by simp only [q11EdgeS005G024082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G024082F00LogH0 = N3.frac (244635412545035079494619522284973751136460687746266533849281137816832203027849388690976572537852482840399253312022363124) (244387880451128079741957453341029989627478160846826099682339362212220864683890523687423033275992865053041927615380613695) := by simp only [q11EdgeS005G024082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G024082F00LogP6 = N3.frac (1170983989800217391242977480500542781790973944352139535278060904274918867206785158793520075747085881744735466569994103503274961) (1504043407407642018064465935681589236447833517707822934416294002533822253504933368324944252867316120578123403152124112484551731716026601653201) := by simp only [q11EdgeS005G024082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (306919387813 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G024082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (581797294757 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 581797294757 ≤ (32041480869 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G024082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (581797294757 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (244387880451128079741957453341029989627478160846826099682339362212220864683890523687423033275992865053041927615380613695 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (142184207717863441542791020981604299317274564172781141044806657984286849998078866639290749024623840241093558800325053032653465897115 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32041480869 : Int) * (244635412545035079494619522284973751136460687746266533849281137816832203027849388690976572537852482840399253312022363124 : Int) * (142184207717863441542791020981604299317274564172781141044806657984286849998078866639290749024623840241093558800325053032653465897115 : Int) = (7838480890941664100560745611727905613206072134792581870506682506760581459499960061955270801898791107274803455319049435737817074756 : Int) * 581797294757 * 244387880451128079741957453341029989627478160846826099682339362212220864683890523687423033275992865053041927615380613695 := by decide +kernel
  have hBridge21 : (q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogH0) = N3.frac (7838480890941664100560745611727905613206072134792581870506682506760581459499960061955270801898791107274803455319049435737817074756) (142184207717863441542791020981604299317274564172781141044806657984286849998078866639290749024623840241093558800325053032653465897115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (142184207717863441542791020981604299317274564172781141044806657984286849998078866639290749024623840241093558800325053032653465897115 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (142184207717863441542791020981604299317274564172781141044806657984286849998078866639290749024623840241093558800325053032653465897115 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (7838480890941664100560745611727905613206072134792581870506682506760581459499960061955270801898791107274803455319049435737817074756 : Int) * (142184207717863441542791020981604299317274564172781141044806657984286849998078866639290749024623840241093558800325053032653465897115 : Int) = (15676961781883328201121491223455811226412144269585163741013365013521162918999920123910541603797582214549606910638098871475634149512 : Int) * 1 * 142184207717863441542791020981604299317274564172781141044806657984286849998078866639290749024623840241093558800325053032653465897115 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogH0)) = N3.frac (15676961781883328201121491223455811226412144269585163741013365013521162918999920123910541603797582214549606910638098871475634149512) (142184207717863441542791020981604299317274564172781141044806657984286849998078866639290749024623840241093558800325053032653465897115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (581797294757 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1504043407407642018064465935681589236447833517707822934416294002533822253504933368324944252867316120578123403152124112484551731716026601653201 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (875048385626866540438190406609527376695838764755922438779361281535741490484255695244992438841039059415488214829616295181821767466203914182880405689567157 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (32041480869 : Int) * (1170983989800217391242977480500542781790973944352139535278060904274918867206785158793520075747085881744735466569994103503274961 : Int) * (875048385626866540438190406609527376695838764755922438779361281535741490484255695244992438841039059415488214829616295181821767466203914182880405689567157 : Int) = (37520061107088956673552951072055962086871533194836549518830539059741653200133358132475700628217683162423937793568255116842990541728221109 : Int) * 581797294757 * 1504043407407642018064465935681589236447833517707822934416294002533822253504933368324944252867316120578123403152124112484551731716026601653201 := by decide +kernel
  have hBridge31 : (q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogP6) = N3.frac (37520061107088956673552951072055962086871533194836549518830539059741653200133358132475700628217683162423937793568255116842990541728221109) (875048385626866540438190406609527376695838764755922438779361281535741490484255695244992438841039059415488214829616295181821767466203914182880405689567157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (581797294757 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (581797294757 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (338488092186563539689049 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (32041480869 : Int) * (32041480869 : Int) * (338488092186563539689049 : Int) = (1026656496278492995161 : Int) * 581797294757 * 581797294757 := by decide +kernel
  have hBridge36 : (q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogY) = N3.frac (1026656496278492995161) (338488092186563539689049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G024082F00LogY ^ 2) = (q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogY) := pow_two q11EdgeS005G024082F00LogY
  have hBridge38 : (q11EdgeS005G024082F00LogY ^ 2) = N3.frac (1026656496278492995161) (338488092186563539689049) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (338488092186563539689049 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (338488092186563539689049 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 338488092186563539689049 - (1026656496278492995161 : Int) * 1) * (338488092186563539689049 : Int) = (337461435690285046693888 : Int) * 1 * 338488092186563539689049 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G024082F00LogY ^ 2)) = N3.frac (337461435690285046693888) (338488092186563539689049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (875048385626866540438190406609527376695838764755922438779361281535741490484255695244992438841039059415488214829616295181821767466203914182880405689567157 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (338488092186563539689049 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (872394306708289174195049238865162437485361083448225399404019068721841094855817443687063412532218912280205095904230480851788215196392324865387403394678784 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (337461435690285046693888 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (37520061107088956673552951072055962086871533194836549518830539059741653200133358132475700628217683162423937793568255116842990541728221109 : Int) * 338488092186563539689049 * (872394306708289174195049238865162437485361083448225399404019068721841094855817443687063412532218912280205095904230480851788215196392324865387403394678784 : Int) = (37520061107088956673552951072055962086871533194836549518830539059741653200133358132475700628217683162423937793568255116842990541728221109 : Int) * 875048385626866540438190406609527376695838764755922438779361281535741490484255695244992438841039059415488214829616295181821767466203914182880405689567157 * (337461435690285046693888 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogP6) / ((1 : Rat) - (q11EdgeS005G024082F00LogY ^ 2))) = N3.frac (37520061107088956673552951072055962086871533194836549518830539059741653200133358132475700628217683162423937793568255116842990541728221109) (872394306708289174195049238865162437485361083448225399404019068721841094855817443687063412532218912280205095904230480851788215196392324865387403394678784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (872394306708289174195049238865162437485361083448225399404019068721841094855817443687063412532218912280205095904230480851788215196392324865387403394678784 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (436197153354144587097524619432581218742680541724112699702009534360920547427908721843531706266109456140102547952115240425894107598196162432693701697339392 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (37520061107088956673552951072055962086871533194836549518830539059741653200133358132475700628217683162423937793568255116842990541728221109 : Int) * (436197153354144587097524619432581218742680541724112699702009534360920547427908721843531706266109456140102547952115240425894107598196162432693701697339392 : Int) = (37520061107088956673552951072055962086871533194836549518830539059741653200133358132475700628217683162423937793568255116842990541728221109 : Int) * 1 * 872394306708289174195049238865162437485361083448225399404019068721841094855817443687063412532218912280205095904230480851788215196392324865387403394678784 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogP6) / ((1 : Rat) - (q11EdgeS005G024082F00LogY ^ 2)))) = N3.frac (37520061107088956673552951072055962086871533194836549518830539059741653200133358132475700628217683162423937793568255116842990541728221109) (436197153354144587097524619432581218742680541724112699702009534360920547427908721843531706266109456140102547952115240425894107598196162432693701697339392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G024082F00LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G024082F00LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G024082F00LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G024082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1227677551253 : Int) * 274877906944 - (306919387813 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge70 : (q11EdgeS005G024082F00LogUp - q11EdgeS005G024082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1227677551252 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (306919387813 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 274877906944 * (1227677551252 : Int) = (1 : Int) * 1099511627776 * (306919387813 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G024082F00LogUp - q11EdgeS005G024082F00LogDown) / q11EdgeS005G024082F00LogDown) = N3.frac (1) (1227677551252) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (142184207717863441542791020981604299317274564172781141044806657984286849998078866639290749024623840241093558800325053032653465897115 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (436197153354144587097524619432581218742680541724112699702009534360920547427908721843531706266109456140102547952115240425894107598196162432693701697339392 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (23990843434477952290363854068791967030847429794826198483610524389850630108534979701394243844636020087705640137366338223424175917900788933798153593353666560 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((15676961781883328201121491223455811226412144269585163741013365013521162918999920123910541603797582214549606910638098871475634149512 : Int) * 436197153354144587097524619432581218742680541724112699702009534360920547427908721843531706266109456140102547952115240425894107598196162432693701697339392 - (37520061107088956673552951072055962086871533194836549518830539059741653200133358132475700628217683162423937793568255116842990541728221109 : Int) * 142184207717863441542791020981604299317274564172781141044806657984286849998078866639290749024623840241093558800325053032653465897115) * (23990843434477952290363854068791967030847429794826198483610524389850630108534979701394243844636020087705640137366338223424175917900788933798153593353666560 : Int) = (2645185015088036552872668044336887142160557206968968008622794098219025911526366814167951999422134728563842414419877873744013191989608286748293518092130333 : Int) * 142184207717863441542791020981604299317274564172781141044806657984286849998078866639290749024623840241093558800325053032653465897115 * 436197153354144587097524619432581218742680541724112699702009534360920547427908721843531706266109456140102547952115240425894107598196162432693701697339392 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogP6) / ((1 : Rat) - (q11EdgeS005G024082F00LogY ^ 2))))) = N3.frac (2645185015088036552872668044336887142160557206968968008622794098219025911526366814167951999422134728563842414419877873744013191989608286748293518092130333) (23990843434477952290363854068791967030847429794826198483610524389850630108534979701394243844636020087705640137366338223424175917900788933798153593353666560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G024082F00LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (23990843434477952290363854068791967030847429794826198483610524389850630108534979701394243844636020087705640137366338223424175917900788933798153593353666560 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (23990843434477952290363854068791967030847429794826198483610524389850630108534979701394243844636020087705640137366338223424175917900788933798153593353666560 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((2645185015088036552872668044336887142160557206968968008622794098219025911526366814167951999422134728563842414419877873744013191989608286748293518092130333 : Int) * 1 + (0 : Int) * 23990843434477952290363854068791967030847429794826198483610524389850630108534979701394243844636020087705640137366338223424175917900788933798153593353666560) * (23990843434477952290363854068791967030847429794826198483610524389850630108534979701394243844636020087705640137366338223424175917900788933798153593353666560 : Int) = (2645185015088036552872668044336887142160557206968968008622794098219025911526366814167951999422134728563842414419877873744013191989608286748293518092130333 : Int) * 23990843434477952290363854068791967030847429794826198483610524389850630108534979701394243844636020087705640137366338223424175917900788933798153593353666560 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogP6) / ((1 : Rat) - (q11EdgeS005G024082F00LogY ^ 2))))) + ((q11EdgeS005G024082F00LogK : Rat) * L2.lo)) = N3.frac (2645185015088036552872668044336887142160557206968968008622794098219025911526366814167951999422134728563842414419877873744013191989608286748293518092130333) (23990843434477952290363854068791967030847429794826198483610524389850630108534979701394243844636020087705640137366338223424175917900788933798153593353666560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (142184207717863441542791020981604299317274564172781141044806657984286849998078866639290749024623840241093558800325053032653465897115 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (436197153354144587097524619432581218742680541724112699702009534360920547427908721843531706266109456140102547952115240425894107598196162432693701697339392 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (23990843434477952290363854068791967030847429794826198483610524389850630108534979701394243844636020087705640137366338223424175917900788933798153593353666560 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((15676961781883328201121491223455811226412144269585163741013365013521162918999920123910541603797582214549606910638098871475634149512 : Int) * 436197153354144587097524619432581218742680541724112699702009534360920547427908721843531706266109456140102547952115240425894107598196162432693701697339392 + (37520061107088956673552951072055962086871533194836549518830539059741653200133358132475700628217683162423937793568255116842990541728221109 : Int) * 142184207717863441542791020981604299317274564172781141044806657984286849998078866639290749024623840241093558800325053032653465897115) * (23990843434477952290363854068791967030847429794826198483610524389850630108534979701394243844636020087705640137366338223424175917900788933798153593353666560 : Int) = (2645185015088040680079389824122121232985175133124797564491445530239472982885663385749804014091529300890911518365025740377170484497671139477253108196452323 : Int) * 142184207717863441542791020981604299317274564172781141044806657984286849998078866639290749024623840241093558800325053032653465897115 * 436197153354144587097524619432581218742680541724112699702009534360920547427908721843531706266109456140102547952115240425894107598196162432693701697339392 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogP6) / ((1 : Rat) - (q11EdgeS005G024082F00LogY ^ 2))))) = N3.frac (2645185015088040680079389824122121232985175133124797564491445530239472982885663385749804014091529300890911518365025740377170484497671139477253108196452323) (23990843434477952290363854068791967030847429794826198483610524389850630108534979701394243844636020087705640137366338223424175917900788933798153593353666560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (23990843434477952290363854068791967030847429794826198483610524389850630108534979701394243844636020087705640137366338223424175917900788933798153593353666560 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1227677551252 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (23990843434477952290363854068791967030847429794826198483610524389850630108534979701394243844636020087705640137366338223424175917900788933798153593353666560 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((2645185015088040680079389824122121232985175133124797564491445530239472982885663385749804014091529300890911518365025740377170484497671139477253108196452323 : Int) * 1227677551252 + (1 : Int) * 23990843434477952290363854068791967030847429794826198483610524389850630108534979701394243844636020087705640137366338223424175917900788933798153593353666560) * (23990843434477952290363854068791967030847429794826198483610524389850630108534979701394243844636020087705640137366338223424175917900788933798153593353666560 : Int) = (2645185015107582328788378440967570680014885222186579624682637475652369234619601603433791418732953275153186823726223359267527255599901931673386235420485603 : Int) * 23990843434477952290363854068791967030847429794826198483610524389850630108534979701394243844636020087705640137366338223424175917900788933798153593353666560 * 1227677551252 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogP6) / ((1 : Rat) - (q11EdgeS005G024082F00LogY ^ 2))))) + ((q11EdgeS005G024082F00LogUp - q11EdgeS005G024082F00LogDown) / q11EdgeS005G024082F00LogDown)) = N3.frac (2645185015107582328788378440967570680014885222186579624682637475652369234619601603433791418732953275153186823726223359267527255599901931673386235420485603) (23990843434477952290363854068791967030847429794826198483610524389850630108534979701394243844636020087705640137366338223424175917900788933798153593353666560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G024082F00LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (23990843434477952290363854068791967030847429794826198483610524389850630108534979701394243844636020087705640137366338223424175917900788933798153593353666560 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (23990843434477952290363854068791967030847429794826198483610524389850630108534979701394243844636020087705640137366338223424175917900788933798153593353666560 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((2645185015107582328788378440967570680014885222186579624682637475652369234619601603433791418732953275153186823726223359267527255599901931673386235420485603 : Int) * 1 + (0 : Int) * 23990843434477952290363854068791967030847429794826198483610524389850630108534979701394243844636020087705640137366338223424175917900788933798153593353666560) * (23990843434477952290363854068791967030847429794826198483610524389850630108534979701394243844636020087705640137366338223424175917900788933798153593353666560 : Int) = (2645185015107582328788378440967570680014885222186579624682637475652369234619601603433791418732953275153186823726223359267527255599901931673386235420485603 : Int) * 23990843434477952290363854068791967030847429794826198483610524389850630108534979701394243844636020087705640137366338223424175917900788933798153593353666560 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogP6) / ((1 : Rat) - (q11EdgeS005G024082F00LogY ^ 2))))) + ((q11EdgeS005G024082F00LogUp - q11EdgeS005G024082F00LogDown) / q11EdgeS005G024082F00LogDown)) + ((q11EdgeS005G024082F00LogK : Rat) * L2.hi)) = N3.frac (2645185015107582328788378440967570680014885222186579624682637475652369234619601603433791418732953275153186823726223359267527255599901931673386235420485603) (23990843434477952290363854068791967030847429794826198483610524389850630108534979701394243844636020087705640137366338223424175917900788933798153593353666560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (23990843434477952290363854068791967030847429794826198483610524389850630108534979701394243844636020087705640137366338223424175917900788933798153593353666560 : Nat) := by decide +kernel
  have hInt113 : (121230072200 : Int) * 23990843434477952290363854068791967030847429794826198483610524389850630108534979701394243844636020087705640137366338223424175917900788933798153593353666560 ≤ (2645185015088036552872668044336887142160557206968968008622794098219025911526366814167951999422134728563842414419877873744013191989608286748293518092130333 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (2645185015088036552872668044336887142160557206968968008622794098219025911526366814167951999422134728563842414419877873744013191989608286748293518092130333 : Int) * 1099511627776 < ((121230072200 : Int)+1) * 23990843434477952290363854068791967030847429794826198483610524389850630108534979701394243844636020087705640137366338223424175917900788933798153593353666560 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogP6) / ((1 : Rat) - (q11EdgeS005G024082F00LogY ^ 2))))) + ((q11EdgeS005G024082F00LogK : Rat) * L2.lo))) = N3.frac (121230072200) 1099511627776 := root129_rdn_cert (121230072200 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (23990843434477952290363854068791967030847429794826198483610524389850630108534979701394243844636020087705640137366338223424175917900788933798153593353666560 : Nat) := by decide +kernel
  have hInt117 : ((121230072202 : Int)-1) * 23990843434477952290363854068791967030847429794826198483610524389850630108534979701394243844636020087705640137366338223424175917900788933798153593353666560 < (2645185015107582328788378440967570680014885222186579624682637475652369234619601603433791418732953275153186823726223359267527255599901931673386235420485603 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (2645185015107582328788378440967570680014885222186579624682637475652369234619601603433791418732953275153186823726223359267527255599901931673386235420485603 : Int) * 1099511627776 ≤ (121230072202 : Int) * 23990843434477952290363854068791967030847429794826198483610524389850630108534979701394243844636020087705640137366338223424175917900788933798153593353666560 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogP6) / ((1 : Rat) - (q11EdgeS005G024082F00LogY ^ 2))))) + ((q11EdgeS005G024082F00LogUp - q11EdgeS005G024082F00LogDown) / q11EdgeS005G024082F00LogDown)) + ((q11EdgeS005G024082F00LogK : Rat) * L2.hi))) = N3.frac (121230072202) 1099511627776 := root129_rup_cert (121230072202 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G024082F00LogPositive.lo = N3.frac (15153759025) (137438953472) := by simp only [q11EdgeS005G024082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G024082F00LogPositive.hi = N3.frac (60615036101) (549755813888) := by simp only [q11EdgeS005G024082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (121230072200 : Int) * 137438953472 = (15153759025 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogP6) / ((1 : Rat) - (q11EdgeS005G024082F00LogY ^ 2))))) + ((q11EdgeS005G024082F00LogK : Rat) * L2.lo))) = q11EdgeS005G024082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (121230072202 : Int) * 549755813888 = (60615036101 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G024082F00LogY * q11EdgeS005G024082F00LogP6) / ((1 : Rat) - (q11EdgeS005G024082F00LogY ^ 2))))) + ((q11EdgeS005G024082F00LogUp - q11EdgeS005G024082F00LogDown) / q11EdgeS005G024082F00LogDown)) + ((q11EdgeS005G024082F00LogK : Rat) * L2.hi))) = q11EdgeS005G024082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G024082F00LogValue : QI := ⟨((15153759025 : Rat) / 137438953472), ((60615036101 : Rat) / 549755813888)⟩
theorem q11EdgeS005G024082F00LogValue_exact : logI q11EdgeS005G024082F00LogArgument = q11EdgeS005G024082F00LogValue := by
  refine q11LogI082_exact q11EdgeS005G024082F00LogArgument q11EdgeS005G024082F00LogK q11EdgeS005G024082F00LogPositive q11EdgeS005G024082F00LogValue q11EdgeS005G024082F00LogK_exact q11EdgeS005G024082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082F00LogArgument = N3.frac (1468399599637491350309248064794454365249073161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1315103002718749470738998702472264354025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1315103002718749470738998702472264354025000000 < (1468399599637491350309248064794454365249073161 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G024082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G024082F00LogPositive.lo = N3.frac (15153759025) (137438953472) := by simp only [q11EdgeS005G024082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G024082F00LogPositive.hi = N3.frac (60615036101) (549755813888) := by simp only [q11EdgeS005G024082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G024082F00LogValue.lo = N3.frac (15153759025) (137438953472) := by simp only [q11EdgeS005G024082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G024082F00LogValue.hi = N3.frac (60615036101) (549755813888) := by simp only [q11EdgeS005G024082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (15153759025 : Int) * 137438953472 = (15153759025 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G024082F00LogPositive.lo = q11EdgeS005G024082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (60615036101 : Int) * 549755813888 = (60615036101 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G024082F00LogPositive.hi = q11EdgeS005G024082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G024082F00AtanMagnitude : Rat := ((25468269252829688911869 : Rat) / 28631571051950000000000)
def q11EdgeS005G024082F00AtanReduced : Rat := ((25468269252829688911869 : Rat) / 28631571051950000000000)
def q11EdgeS005G024082F00AtanRatio : Rat := ((15978363855468755647476 : Rat) / 190931091966289066735607)
def q11EdgeS005G024082F00AtanDown : Rat := ((92014331825 : Rat) / 1099511627776)
def q11EdgeS005G024082F00AtanUp : Rat := ((46007165913 : Rat) / 549755813888)
def q11EdgeS005G024082F00AtanIndex : Nat := 3
theorem q11EdgeS005G024082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G024082F00AtanArgument = q11EdgeS005G024082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G024082F00AtanArgument = N3.frac (25468269252829688911869) (28631571051950000000000) := by simp only [q11EdgeS005G024082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 28631571051950000000000 ≤ (25468269252829688911869 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G024082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G024082F00AtanMagnitude = N3.frac (25468269252829688911869) (28631571051950000000000) := by simp only [q11EdgeS005G024082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (25468269252829688911869 : Int) * 28631571051950000000000 = (25468269252829688911869 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G024082F00AtanArgument = q11EdgeS005G024082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G024082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G024082F00AtanMagnitude = q11EdgeS005G024082F00AtanReduced := by
  have hBridge1 : q11EdgeS005G024082F00AtanMagnitude = N3.frac (25468269252829688911869) (28631571051950000000000) := by simp only [q11EdgeS005G024082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (25468269252829688911869 : Int) * 1 ≤ (1 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G024082F00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G024082F00AtanReduced = N3.frac (25468269252829688911869) (28631571051950000000000) := by simp only [q11EdgeS005G024082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (25468269252829688911869 : Int) * 28631571051950000000000 = (25468269252829688911869 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G024082F00AtanMagnitude = q11EdgeS005G024082F00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G024082F00AtanIndex_exact : atIdx q11EdgeS005G024082F00AtanReduced = q11EdgeS005G024082F00AtanIndex := by
  have hBridge1 : q11EdgeS005G024082F00AtanReduced = N3.frac (25468269252829688911869) (28631571051950000000000) := by simp only [q11EdgeS005G024082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 28631571051950000000000 ≤ (25468269252829688911869 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G024082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 28631571051950000000000 ≤ (25468269252829688911869 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G024082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 28631571051950000000000 ≤ (25468269252829688911869 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G024082F00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G024082F00AtanIndex]
theorem q11EdgeS005G024082F00AtanRatio_exact : (q11EdgeS005G024082F00AtanReduced - (q11EdgeS005G024082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G024082F00AtanReduced * ((q11EdgeS005G024082F00AtanIndex : Rat) / 4)) = q11EdgeS005G024082F00AtanRatio := by
  have hBridge1 : q11EdgeS005G024082F00AtanReduced = N3.frac (25468269252829688911869) (28631571051950000000000) := by simp only [q11EdgeS005G024082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G024082F00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G024082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G024082F00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G024082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((25468269252829688911869 : Int) * 4 - (3 : Int) * 28631571051950000000000) * (28631571051950000000000 : Int) = (3994590963867188911869 : Int) * 28631571051950000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G024082F00AtanReduced - ((q11EdgeS005G024082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (3994590963867188911869) (28631571051950000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (114526284207800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (25468269252829688911869 : Int) * (3 : Int) * (114526284207800000000000 : Int) = (76404807758489066735607 : Int) * 28631571051950000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082F00AtanReduced * ((q11EdgeS005G024082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (76404807758489066735607) (114526284207800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (114526284207800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (114526284207800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 114526284207800000000000 + (76404807758489066735607 : Int) * 1) * (114526284207800000000000 : Int) = (190931091966289066735607 : Int) * 1 * 114526284207800000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G024082F00AtanReduced * ((q11EdgeS005G024082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (190931091966289066735607) (114526284207800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (114526284207800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (190931091966289066735607 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (190931091966289066735607 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (3994590963867188911869 : Int) * 114526284207800000000000 * (190931091966289066735607 : Int) = (15978363855468755647476 : Int) * 28631571051950000000000 * (190931091966289066735607 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G024082F00AtanReduced - ((q11EdgeS005G024082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G024082F00AtanReduced * ((q11EdgeS005G024082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (15978363855468755647476) (190931091966289066735607) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G024082F00AtanRatio = N3.frac (15978363855468755647476) (190931091966289066735607) := by simp only [q11EdgeS005G024082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (190931091966289066735607 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (190931091966289066735607 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (15978363855468755647476 : Int) * 190931091966289066735607 = (15978363855468755647476 : Int) * 190931091966289066735607 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G024082F00AtanReduced - ((q11EdgeS005G024082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G024082F00AtanReduced * ((q11EdgeS005G024082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G024082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G024082F00AtanDown_exact : rdn q11EdgeS005G024082F00AtanRatio = q11EdgeS005G024082F00AtanDown := by
  have hBridge1 : q11EdgeS005G024082F00AtanRatio = N3.frac (15978363855468755647476) (190931091966289066735607) := by simp only [q11EdgeS005G024082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (190931091966289066735607 : Nat) := by decide +kernel
  have hInt3 : (92014331825 : Int) * 190931091966289066735607 ≤ (15978363855468755647476 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (15978363855468755647476 : Int) * 1099511627776 < ((92014331825 : Int)+1) * 190931091966289066735607 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G024082F00AtanRatio) = N3.frac (92014331825) 1099511627776 := root129_rdn_cert (92014331825 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G024082F00AtanDown = N3.frac (92014331825) (1099511627776) := by simp only [q11EdgeS005G024082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (92014331825 : Int) * 1099511627776 = (92014331825 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G024082F00AtanRatio) = q11EdgeS005G024082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G024082F00AtanUp_exact : rup q11EdgeS005G024082F00AtanRatio = q11EdgeS005G024082F00AtanUp := by
  have hBridge1 : q11EdgeS005G024082F00AtanRatio = N3.frac (15978363855468755647476) (190931091966289066735607) := by simp only [q11EdgeS005G024082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (190931091966289066735607 : Nat) := by decide +kernel
  have hInt3 : ((92014331826 : Int)-1) * 190931091966289066735607 < (15978363855468755647476 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (15978363855468755647476 : Int) * 1099511627776 ≤ (92014331826 : Int) * 190931091966289066735607 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G024082F00AtanRatio) = N3.frac (92014331826) 1099511627776 := root129_rup_cert (92014331826 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G024082F00AtanUp = N3.frac (46007165913) (549755813888) := by simp only [q11EdgeS005G024082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (92014331826 : Int) * 549755813888 = (46007165913 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G024082F00AtanRatio) = q11EdgeS005G024082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G024082F00AtanH0 : Rat := ((1785339083562750347565045771742676059345841447943836426521700994911047658600210904725500391645127910348457636351939971660193 : Rat) / (693 * 2 ^ 400))
def q11EdgeS005G024082F00AtanH1 : Rat := ((491349968486436802511952613064897670562560598423629469413266137957635171946433458021427504169674431 : Rat) / (693 * 2 ^ 320))
def q11EdgeS005G024082F00AtanH2 : Rat := ((1218333056943042035815023116192271131045855847622695321705921157603274657893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G024082F00AtanH3 : Rat := ((143905041882330630763899789538803051515318951983999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G024082F00AtanH4 : Rat := ((13221984280410110051292311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G024082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G024082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G024082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G024082F00AtanP1 : Rat := ((8466637261201207830625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G024082F00AtanP2 : Rat := ((71683946512760689552989688427354818687890625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G024082F00AtanP3 : Rat := ((606921972574894037513867042212558955762256626092908806613525390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G024082F00AtanP4 : Rat := ((5138588187644335424602078678424124092934246895541205548939803249509870174756011962890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G024082F00AtanP5 : Rat := ((43506562219477914303229382596653348311276206591167841370133684192108536889410039041159561698307895660400390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G024082F00AtanP6 : Rat := ((368354280794200430208419479579902615216693306786369832002699350779461546846605087305407237212890340542638521863718092441558837890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G024082F00AtanH6_exact : hsum (-q11EdgeS005G024082F00AtanDown ^ 2) 6 0 = q11EdgeS005G024082F00AtanH6 := by
  have hBridge1 : q11EdgeS005G024082F00AtanDown = N3.frac (92014331825) (1099511627776) := by simp only [q11EdgeS005G024082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92014331825 : Int) * (92014331825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8466637261201207830625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082F00AtanDown * q11EdgeS005G024082F00AtanDown) = N3.frac (8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F00AtanDown ^ 2) = (q11EdgeS005G024082F00AtanDown * q11EdgeS005G024082F00AtanDown) := pow_two q11EdgeS005G024082F00AtanDown
  have hBridge8 : (q11EdgeS005G024082F00AtanDown ^ 2) = N3.frac (8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082F00AtanDown ^ 2)) = N3.frac (-8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G024082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G024082F00AtanH5_exact : hsum (-q11EdgeS005G024082F00AtanDown ^ 2) 5 1 = q11EdgeS005G024082F00AtanH5 := by
  have hBridge1 : q11EdgeS005G024082F00AtanDown = N3.frac (92014331825) (1099511627776) := by simp only [q11EdgeS005G024082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92014331825 : Int) * (92014331825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8466637261201207830625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082F00AtanDown * q11EdgeS005G024082F00AtanDown) = N3.frac (8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F00AtanDown ^ 2) = (q11EdgeS005G024082F00AtanDown * q11EdgeS005G024082F00AtanDown) := pow_two q11EdgeS005G024082F00AtanDown
  have hBridge8 : (q11EdgeS005G024082F00AtanDown ^ 2) = N3.frac (8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082F00AtanDown ^ 2)) = N3.frac (-8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-8466637261201207830625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G024082F00AtanDown ^ 2)) * q11EdgeS005G024082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G024082F00AtanDown ^ 2)) * q11EdgeS005G024082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G024082F00AtanDown ^ 2)) * q11EdgeS005G024082F00AtanH6)) = q11EdgeS005G024082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082F00AtanDown ^ 2) 5 0 q11EdgeS005G024082F00AtanH6 q11EdgeS005G024082F00AtanH5 q11EdgeS005G024082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_eec1f2a9304ee65d : q11EdgeS005G024082F00AtanH4 = N3.frac (13221984280410110051292311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G024082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F00AtanH4_exact : hsum (-q11EdgeS005G024082F00AtanDown ^ 2) 4 2 = q11EdgeS005G024082F00AtanH4 := by
  have hBridge1 : q11EdgeS005G024082F00AtanDown = N3.frac (92014331825) (1099511627776) := by simp only [q11EdgeS005G024082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92014331825 : Int) * (92014331825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8466637261201207830625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082F00AtanDown * q11EdgeS005G024082F00AtanDown) = N3.frac (8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F00AtanDown ^ 2) = (q11EdgeS005G024082F00AtanDown * q11EdgeS005G024082F00AtanDown) := pow_two q11EdgeS005G024082F00AtanDown
  have hBridge8 : (q11EdgeS005G024082F00AtanDown ^ 2) = N3.frac (8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082F00AtanDown ^ 2)) = N3.frac (-8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082F00AtanH4 = N3.frac (13221984280410110051292311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eec1f2a9304ee65d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8466637261201207830625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8466637261201207830625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G024082F00AtanDown ^ 2)) * q11EdgeS005G024082F00AtanH5) = N3.frac (-8466637261201207830625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8466637261201207830625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13221984280410110051292311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G024082F00AtanDown ^ 2)) * q11EdgeS005G024082F00AtanH5)) = N3.frac (13221984280410110051292311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13221984280410110051292311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13221984280410110051292311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G024082F00AtanDown ^ 2)) * q11EdgeS005G024082F00AtanH5)) = q11EdgeS005G024082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082F00AtanDown ^ 2) 4 1 q11EdgeS005G024082F00AtanH5 q11EdgeS005G024082F00AtanH4 q11EdgeS005G024082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_96dd6e434ac27029 : q11EdgeS005G024082F00AtanH3 = N3.frac (143905041882330630763899789538803051515318951983999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G024082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F00AtanH3_exact : hsum (-q11EdgeS005G024082F00AtanDown ^ 2) 3 3 = q11EdgeS005G024082F00AtanH3 := by
  have hBridge1 : q11EdgeS005G024082F00AtanDown = N3.frac (92014331825) (1099511627776) := by simp only [q11EdgeS005G024082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92014331825 : Int) * (92014331825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8466637261201207830625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082F00AtanDown * q11EdgeS005G024082F00AtanDown) = N3.frac (8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F00AtanDown ^ 2) = (q11EdgeS005G024082F00AtanDown * q11EdgeS005G024082F00AtanDown) := pow_two q11EdgeS005G024082F00AtanDown
  have hBridge8 : (q11EdgeS005G024082F00AtanDown ^ 2) = N3.frac (8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082F00AtanDown ^ 2)) = N3.frac (-8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082F00AtanH3 = N3.frac (143905041882330630763899789538803051515318951983999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_96dd6e434ac27029
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082F00AtanH4 = N3.frac (13221984280410110051292311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eec1f2a9304ee65d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8466637261201207830625 : Int) * (13221984280410110051292311 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-111945744775536876895001271444138204374052824375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082F00AtanDown ^ 2)) * q11EdgeS005G024082F00AtanH4) = N3.frac (-111945744775536876895001271444138204374052824375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-111945744775536876895001271444138204374052824375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143905041882330630763899789538803051515318951983999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G024082F00AtanDown ^ 2)) * q11EdgeS005G024082F00AtanH4)) = N3.frac (143905041882330630763899789538803051515318951983999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143905041882330630763899789538803051515318951983999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143905041882330630763899789538803051515318951983999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G024082F00AtanDown ^ 2)) * q11EdgeS005G024082F00AtanH4)) = q11EdgeS005G024082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082F00AtanDown ^ 2) 3 2 q11EdgeS005G024082F00AtanH4 q11EdgeS005G024082F00AtanH3 q11EdgeS005G024082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5e26299d8e9d72f0 : q11EdgeS005G024082F00AtanH2 = N3.frac (1218333056943042035815023116192271131045855847622695321705921157603274657893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G024082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F00AtanH2_exact : hsum (-q11EdgeS005G024082F00AtanDown ^ 2) 2 4 = q11EdgeS005G024082F00AtanH2 := by
  have hBridge1 : q11EdgeS005G024082F00AtanDown = N3.frac (92014331825) (1099511627776) := by simp only [q11EdgeS005G024082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92014331825 : Int) * (92014331825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8466637261201207830625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082F00AtanDown * q11EdgeS005G024082F00AtanDown) = N3.frac (8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F00AtanDown ^ 2) = (q11EdgeS005G024082F00AtanDown * q11EdgeS005G024082F00AtanDown) := pow_two q11EdgeS005G024082F00AtanDown
  have hBridge8 : (q11EdgeS005G024082F00AtanDown ^ 2) = N3.frac (8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082F00AtanDown ^ 2)) = N3.frac (-8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082F00AtanH2 = N3.frac (1218333056943042035815023116192271131045855847622695321705921157603274657893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5e26299d8e9d72f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082F00AtanH3 = N3.frac (143905041882330630763899789538803051515318951983999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_96dd6e434ac27029
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8466637261201207830625 : Int) * (143905041882330630763899789538803051515318951983999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1218391789675660917240410364514280084518098582421723254470387978502169375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082F00AtanDown ^ 2)) * q11EdgeS005G024082F00AtanH3) = N3.frac (-1218391789675660917240410364514280084518098582421723254470387978502169375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1218391789675660917240410364514280084518098582421723254470387978502169375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218333056943042035815023116192271131045855847622695321705921157603274657893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G024082F00AtanDown ^ 2)) * q11EdgeS005G024082F00AtanH3)) = N3.frac (1218333056943042035815023116192271131045855847622695321705921157603274657893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218333056943042035815023116192271131045855847622695321705921157603274657893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218333056943042035815023116192271131045855847622695321705921157603274657893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G024082F00AtanDown ^ 2)) * q11EdgeS005G024082F00AtanH3)) = q11EdgeS005G024082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082F00AtanDown ^ 2) 2 3 q11EdgeS005G024082F00AtanH3 q11EdgeS005G024082F00AtanH2 q11EdgeS005G024082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_142390b7960ef057 : q11EdgeS005G024082F00AtanH1 = N3.frac (491349968486436802511952613064897670562560598423629469413266137957635171946433458021427504169674431) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G024082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F00AtanH1_exact : hsum (-q11EdgeS005G024082F00AtanDown ^ 2) 1 5 = q11EdgeS005G024082F00AtanH1 := by
  have hBridge1 : q11EdgeS005G024082F00AtanDown = N3.frac (92014331825) (1099511627776) := by simp only [q11EdgeS005G024082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92014331825 : Int) * (92014331825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8466637261201207830625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082F00AtanDown * q11EdgeS005G024082F00AtanDown) = N3.frac (8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F00AtanDown ^ 2) = (q11EdgeS005G024082F00AtanDown * q11EdgeS005G024082F00AtanDown) := pow_two q11EdgeS005G024082F00AtanDown
  have hBridge8 : (q11EdgeS005G024082F00AtanDown ^ 2) = N3.frac (8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082F00AtanDown ^ 2)) = N3.frac (-8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082F00AtanH1 = N3.frac (491349968486436802511952613064897670562560598423629469413266137957635171946433458021427504169674431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_142390b7960ef057
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082F00AtanH2 = N3.frac (1218333056943042035815023116192271131045855847622695321705921157603274657893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5e26299d8e9d72f0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8466637261201207830625 : Int) * (1218333056943042035815023116192271131045855847622695321705921157603274657893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-2063036811293426521297401060268867910664146240757320444500473449297584708894509033876737912674625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082F00AtanDown ^ 2)) * q11EdgeS005G024082F00AtanH2) = N3.frac (-2063036811293426521297401060268867910664146240757320444500473449297584708894509033876737912674625) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-2063036811293426521297401060268867910664146240757320444500473449297584708894509033876737912674625 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (491349968486436802511952613064897670562560598423629469413266137957635171946433458021427504169674431 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G024082F00AtanDown ^ 2)) * q11EdgeS005G024082F00AtanH2)) = N3.frac (491349968486436802511952613064897670562560598423629469413266137957635171946433458021427504169674431) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (491349968486436802511952613064897670562560598423629469413266137957635171946433458021427504169674431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (491349968486436802511952613064897670562560598423629469413266137957635171946433458021427504169674431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G024082F00AtanDown ^ 2)) * q11EdgeS005G024082F00AtanH2)) = q11EdgeS005G024082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082F00AtanDown ^ 2) 1 4 q11EdgeS005G024082F00AtanH2 q11EdgeS005G024082F00AtanH1 q11EdgeS005G024082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b7dc9c806f442d2c : q11EdgeS005G024082F00AtanH0 = N3.frac (1785339083562750347565045771742676059345841447943836426521700994911047658600210904725500391645127910348457636351939971660193) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G024082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F00AtanH0_exact : hsum (-q11EdgeS005G024082F00AtanDown ^ 2) 0 6 = q11EdgeS005G024082F00AtanH0 := by
  have hBridge1 : q11EdgeS005G024082F00AtanDown = N3.frac (92014331825) (1099511627776) := by simp only [q11EdgeS005G024082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92014331825 : Int) * (92014331825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8466637261201207830625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082F00AtanDown * q11EdgeS005G024082F00AtanDown) = N3.frac (8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F00AtanDown ^ 2) = (q11EdgeS005G024082F00AtanDown * q11EdgeS005G024082F00AtanDown) := pow_two q11EdgeS005G024082F00AtanDown
  have hBridge8 : (q11EdgeS005G024082F00AtanDown ^ 2) = N3.frac (8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082F00AtanDown ^ 2)) = N3.frac (-8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082F00AtanH0 = N3.frac (1785339083562750347565045771742676059345841447943836426521700994911047658600210904725500391645127910348457636351939971660193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b7dc9c806f442d2c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082F00AtanH1 = N3.frac (491349968486436802511952613064897670562560598423629469413266137957635171946433458021427504169674431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_142390b7960ef057
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8466637261201207830625 : Int) * (491349968486436802511952613064897670562560598423629469413266137957635171946433458021427504169674431 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-4160081951477305066506214455411169564644666486815467869945939171621143457460043152843838178007606836623261825174041249375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082F00AtanDown ^ 2)) * q11EdgeS005G024082F00AtanH1) = N3.frac (-4160081951477305066506214455411169564644666486815467869945939171621143457460043152843838178007606836623261825174041249375) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-4160081951477305066506214455411169564644666486815467869945939171621143457460043152843838178007606836623261825174041249375 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1785339083562750347565045771742676059345841447943836426521700994911047658600210904725500391645127910348457636351939971660193 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G024082F00AtanDown ^ 2)) * q11EdgeS005G024082F00AtanH1)) = N3.frac (1785339083562750347565045771742676059345841447943836426521700994911047658600210904725500391645127910348457636351939971660193) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1785339083562750347565045771742676059345841447943836426521700994911047658600210904725500391645127910348457636351939971660193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1785339083562750347565045771742676059345841447943836426521700994911047658600210904725500391645127910348457636351939971660193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G024082F00AtanDown ^ 2)) * q11EdgeS005G024082F00AtanH1)) = q11EdgeS005G024082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082F00AtanDown ^ 2) 0 5 q11EdgeS005G024082F00AtanH1 q11EdgeS005G024082F00AtanH0 q11EdgeS005G024082F00AtanH1_exact hBridge33
theorem q11EdgeS005G024082F00AtanP0_exact : (q11EdgeS005G024082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G024082F00AtanP0 := by
  have hBridge1 : q11EdgeS005G024082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G024082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9b9a0fa1bf2f230f : q11EdgeS005G024082F00AtanP1 = N3.frac (8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G024082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F00AtanP1_exact : (q11EdgeS005G024082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G024082F00AtanP1 := by
  have hBridge1 : q11EdgeS005G024082F00AtanP1 = N3.frac (8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9b9a0fa1bf2f230f
  have hBridge2 : q11EdgeS005G024082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082F00AtanDown = N3.frac (92014331825) (1099511627776) := by simp only [q11EdgeS005G024082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92014331825 : Int) * (92014331825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8466637261201207830625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082F00AtanDown * q11EdgeS005G024082F00AtanDown) = N3.frac (8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F00AtanDown ^ 2) = (q11EdgeS005G024082F00AtanDown * q11EdgeS005G024082F00AtanDown) := pow_two q11EdgeS005G024082F00AtanDown
  have hBridge10 : (q11EdgeS005G024082F00AtanDown ^ 2) = N3.frac (8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8466637261201207830625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8466637261201207830625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082F00AtanP0 * (q11EdgeS005G024082F00AtanDown ^ 2)) = N3.frac (8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8466637261201207830625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8466637261201207830625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082F00AtanP0 * (q11EdgeS005G024082F00AtanDown ^ 2)) = q11EdgeS005G024082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F00AtanDown ^ 2) 0 q11EdgeS005G024082F00AtanP0 q11EdgeS005G024082F00AtanP1 q11EdgeS005G024082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ee163543664735b6 : q11EdgeS005G024082F00AtanP2 = N3.frac (71683946512760689552989688427354818687890625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G024082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F00AtanP2_exact : (q11EdgeS005G024082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G024082F00AtanP2 := by
  have hBridge1 : q11EdgeS005G024082F00AtanP2 = N3.frac (71683946512760689552989688427354818687890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ee163543664735b6
  have hBridge2 : q11EdgeS005G024082F00AtanP1 = N3.frac (8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9b9a0fa1bf2f230f
  have hBridge3 : q11EdgeS005G024082F00AtanDown = N3.frac (92014331825) (1099511627776) := by simp only [q11EdgeS005G024082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92014331825 : Int) * (92014331825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8466637261201207830625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082F00AtanDown * q11EdgeS005G024082F00AtanDown) = N3.frac (8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F00AtanDown ^ 2) = (q11EdgeS005G024082F00AtanDown * q11EdgeS005G024082F00AtanDown) := pow_two q11EdgeS005G024082F00AtanDown
  have hBridge10 : (q11EdgeS005G024082F00AtanDown ^ 2) = N3.frac (8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8466637261201207830625 : Int) * (8466637261201207830625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (71683946512760689552989688427354818687890625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082F00AtanP1 * (q11EdgeS005G024082F00AtanDown ^ 2)) = N3.frac (71683946512760689552989688427354818687890625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71683946512760689552989688427354818687890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (71683946512760689552989688427354818687890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082F00AtanP1 * (q11EdgeS005G024082F00AtanDown ^ 2)) = q11EdgeS005G024082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F00AtanDown ^ 2) 1 q11EdgeS005G024082F00AtanP1 q11EdgeS005G024082F00AtanP2 q11EdgeS005G024082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7cf9a9fe8289cf08 : q11EdgeS005G024082F00AtanP3 = N3.frac (606921972574894037513867042212558955762256626092908806613525390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G024082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F00AtanP3_exact : (q11EdgeS005G024082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G024082F00AtanP3 := by
  have hBridge1 : q11EdgeS005G024082F00AtanP3 = N3.frac (606921972574894037513867042212558955762256626092908806613525390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7cf9a9fe8289cf08
  have hBridge2 : q11EdgeS005G024082F00AtanP2 = N3.frac (71683946512760689552989688427354818687890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ee163543664735b6
  have hBridge3 : q11EdgeS005G024082F00AtanDown = N3.frac (92014331825) (1099511627776) := by simp only [q11EdgeS005G024082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92014331825 : Int) * (92014331825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8466637261201207830625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082F00AtanDown * q11EdgeS005G024082F00AtanDown) = N3.frac (8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F00AtanDown ^ 2) = (q11EdgeS005G024082F00AtanDown * q11EdgeS005G024082F00AtanDown) := pow_two q11EdgeS005G024082F00AtanDown
  have hBridge10 : (q11EdgeS005G024082F00AtanDown ^ 2) = N3.frac (8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (71683946512760689552989688427354818687890625 : Int) * (8466637261201207830625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (606921972574894037513867042212558955762256626092908806613525390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082F00AtanP2 * (q11EdgeS005G024082F00AtanDown ^ 2)) = N3.frac (606921972574894037513867042212558955762256626092908806613525390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (606921972574894037513867042212558955762256626092908806613525390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (606921972574894037513867042212558955762256626092908806613525390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082F00AtanP2 * (q11EdgeS005G024082F00AtanDown ^ 2)) = q11EdgeS005G024082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F00AtanDown ^ 2) 2 q11EdgeS005G024082F00AtanP2 q11EdgeS005G024082F00AtanP3 q11EdgeS005G024082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_749ff17131e3d3c4 : q11EdgeS005G024082F00AtanP4 = N3.frac (5138588187644335424602078678424124092934246895541205548939803249509870174756011962890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G024082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F00AtanP4_exact : (q11EdgeS005G024082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G024082F00AtanP4 := by
  have hBridge1 : q11EdgeS005G024082F00AtanP4 = N3.frac (5138588187644335424602078678424124092934246895541205548939803249509870174756011962890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_749ff17131e3d3c4
  have hBridge2 : q11EdgeS005G024082F00AtanP3 = N3.frac (606921972574894037513867042212558955762256626092908806613525390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7cf9a9fe8289cf08
  have hBridge3 : q11EdgeS005G024082F00AtanDown = N3.frac (92014331825) (1099511627776) := by simp only [q11EdgeS005G024082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92014331825 : Int) * (92014331825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8466637261201207830625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082F00AtanDown * q11EdgeS005G024082F00AtanDown) = N3.frac (8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F00AtanDown ^ 2) = (q11EdgeS005G024082F00AtanDown * q11EdgeS005G024082F00AtanDown) := pow_two q11EdgeS005G024082F00AtanDown
  have hBridge10 : (q11EdgeS005G024082F00AtanDown ^ 2) = N3.frac (8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (606921972574894037513867042212558955762256626092908806613525390625 : Int) * (8466637261201207830625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5138588187644335424602078678424124092934246895541205548939803249509870174756011962890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082F00AtanP3 * (q11EdgeS005G024082F00AtanDown ^ 2)) = N3.frac (5138588187644335424602078678424124092934246895541205548939803249509870174756011962890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5138588187644335424602078678424124092934246895541205548939803249509870174756011962890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5138588187644335424602078678424124092934246895541205548939803249509870174756011962890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082F00AtanP3 * (q11EdgeS005G024082F00AtanDown ^ 2)) = q11EdgeS005G024082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F00AtanDown ^ 2) 3 q11EdgeS005G024082F00AtanP3 q11EdgeS005G024082F00AtanP4 q11EdgeS005G024082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1a2be577e95c2556 : q11EdgeS005G024082F00AtanP5 = N3.frac (43506562219477914303229382596653348311276206591167841370133684192108536889410039041159561698307895660400390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G024082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F00AtanP5_exact : (q11EdgeS005G024082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G024082F00AtanP5 := by
  have hBridge1 : q11EdgeS005G024082F00AtanP5 = N3.frac (43506562219477914303229382596653348311276206591167841370133684192108536889410039041159561698307895660400390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1a2be577e95c2556
  have hBridge2 : q11EdgeS005G024082F00AtanP4 = N3.frac (5138588187644335424602078678424124092934246895541205548939803249509870174756011962890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_749ff17131e3d3c4
  have hBridge3 : q11EdgeS005G024082F00AtanDown = N3.frac (92014331825) (1099511627776) := by simp only [q11EdgeS005G024082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92014331825 : Int) * (92014331825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8466637261201207830625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082F00AtanDown * q11EdgeS005G024082F00AtanDown) = N3.frac (8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F00AtanDown ^ 2) = (q11EdgeS005G024082F00AtanDown * q11EdgeS005G024082F00AtanDown) := pow_two q11EdgeS005G024082F00AtanDown
  have hBridge10 : (q11EdgeS005G024082F00AtanDown ^ 2) = N3.frac (8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5138588187644335424602078678424124092934246895541205548939803249509870174756011962890625 : Int) * (8466637261201207830625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (43506562219477914303229382596653348311276206591167841370133684192108536889410039041159561698307895660400390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082F00AtanP4 * (q11EdgeS005G024082F00AtanDown ^ 2)) = N3.frac (43506562219477914303229382596653348311276206591167841370133684192108536889410039041159561698307895660400390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43506562219477914303229382596653348311276206591167841370133684192108536889410039041159561698307895660400390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (43506562219477914303229382596653348311276206591167841370133684192108536889410039041159561698307895660400390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082F00AtanP4 * (q11EdgeS005G024082F00AtanDown ^ 2)) = q11EdgeS005G024082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F00AtanDown ^ 2) 4 q11EdgeS005G024082F00AtanP4 q11EdgeS005G024082F00AtanP5 q11EdgeS005G024082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d560ac3292f8894d : q11EdgeS005G024082F00AtanP6 = N3.frac (368354280794200430208419479579902615216693306786369832002699350779461546846605087305407237212890340542638521863718092441558837890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G024082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F00AtanP6_exact : (q11EdgeS005G024082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G024082F00AtanP6 := by
  have hBridge1 : q11EdgeS005G024082F00AtanP6 = N3.frac (368354280794200430208419479579902615216693306786369832002699350779461546846605087305407237212890340542638521863718092441558837890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d560ac3292f8894d
  have hBridge2 : q11EdgeS005G024082F00AtanP5 = N3.frac (43506562219477914303229382596653348311276206591167841370133684192108536889410039041159561698307895660400390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1a2be577e95c2556
  have hBridge3 : q11EdgeS005G024082F00AtanDown = N3.frac (92014331825) (1099511627776) := by simp only [q11EdgeS005G024082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92014331825 : Int) * (92014331825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8466637261201207830625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082F00AtanDown * q11EdgeS005G024082F00AtanDown) = N3.frac (8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F00AtanDown ^ 2) = (q11EdgeS005G024082F00AtanDown * q11EdgeS005G024082F00AtanDown) := pow_two q11EdgeS005G024082F00AtanDown
  have hBridge10 : (q11EdgeS005G024082F00AtanDown ^ 2) = N3.frac (8466637261201207830625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43506562219477914303229382596653348311276206591167841370133684192108536889410039041159561698307895660400390625 : Int) * (8466637261201207830625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (368354280794200430208419479579902615216693306786369832002699350779461546846605087305407237212890340542638521863718092441558837890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082F00AtanP5 * (q11EdgeS005G024082F00AtanDown ^ 2)) = N3.frac (368354280794200430208419479579902615216693306786369832002699350779461546846605087305407237212890340542638521863718092441558837890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (368354280794200430208419479579902615216693306786369832002699350779461546846605087305407237212890340542638521863718092441558837890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (368354280794200430208419479579902615216693306786369832002699350779461546846605087305407237212890340542638521863718092441558837890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082F00AtanP5 * (q11EdgeS005G024082F00AtanDown ^ 2)) = q11EdgeS005G024082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F00AtanDown ^ 2) 5 q11EdgeS005G024082F00AtanP5 q11EdgeS005G024082F00AtanP6 q11EdgeS005G024082F00AtanP5_exact hBridge19
def q11EdgeS005G024082F00AtanSeries : QI := ⟨((198598444356735458907773500614470150202735395023902788604050128286121787489546156771095263375104249418477905262439483858773452168117477366498490211148391515975 : Rat) / (693 * 2 ^ 520)), ((198598444358902444261450845484750532990348933314831267076880254679477888286639512475156790997985235488792085617270733940643306096564394862597412537604420139193 : Rat) / (693 * 2 ^ 520))⟩
def q11EdgeS005G024082F00AtanShifted : QI := ⟨((824577281123837442830824666108448772097699954326627912173480311943001714390600877447881997700778263944817127292906677640796435593868456789441054504145621795899836541233510643 : Rat) / (330448150634765625 * 2 ^ 520)), ((824577281124870741969874194830980872324032984511283188101316723287937968949854826275944683827453046646488082602927336174450403975914233925961814608943905582816119624578385677 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS005G024082F00AtanPositive : QI := ⟨((824577281123837442830824666108448772097699954326627912173480311943001714390600877447881997700778263944817127292906677640796435593868456789441054504145621795899836541233510643 : Rat) / (330448150634765625 * 2 ^ 520)), ((824577281124870741969874194830980872324032984511283188101316723287937968949854826275944683827453046646488082602927336174450403975914233925961814608943905582816119624578385677 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS005G024082F00AtanValue : QI := ⟨((799337376003 : Rat) / 1099511627776), ((799337376005 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_bb37c59ded1e37dc : q11EdgeS005G024082F00AtanSeries.lo = N3.frac (198598444356735458907773500614470150202735395023902788604050128286121787489546156771095263375104249418477905262439483858773452168117477366498490211148391515975) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_710a7bb9fc2516a2 : q11EdgeS005G024082F00AtanSeries.hi = N3.frac (198598444358902444261450845484750532990348933314831267076880254679477888286639512475156790997985235488792085617270733940643306096564394862597412537604420139193) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F00AtanSeries_exact : atser q11EdgeS005G024082F00AtanRatio = q11EdgeS005G024082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G024082F00AtanRatio q11EdgeS005G024082F00AtanDown q11EdgeS005G024082F00AtanUp q11EdgeS005G024082F00AtanH0 q11EdgeS005G024082F00AtanP6 q11EdgeS005G024082F00AtanSeries
    q11EdgeS005G024082F00AtanDown_exact q11EdgeS005G024082F00AtanUp_exact q11EdgeS005G024082F00AtanH0_exact q11EdgeS005G024082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082F00AtanDown = N3.frac (92014331825) (1099511627776) := by simp only [q11EdgeS005G024082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G024082F00AtanUp = N3.frac (46007165913) (549755813888) := by simp only [q11EdgeS005G024082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G024082F00AtanH0 = N3.frac (1785339083562750347565045771742676059345841447943836426521700994911047658600210904725500391645127910348457636351939971660193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b7dc9c806f442d2c
  have hBridge7 : q11EdgeS005G024082F00AtanP6 = N3.frac (368354280794200430208419479579902615216693306786369832002699350779461546846605087305407237212890340542638521863718092441558837890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d560ac3292f8894d
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (92014331825 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G024082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (92014331825 : Int) * (1785339083562750347565045771742676059345841447943836426521700994911047658600210904725500391645127910348457636351939971660193 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (164276782855084313690484202412443803438131647424942628913490025909177775616829121202395653576002257187371832328242587034822094845542225 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G024082F00AtanDown * q11EdgeS005G024082F00AtanH0) = N3.frac (164276782855084313690484202412443803438131647424942628913490025909177775616829121202395653576002257187371832328242587034822094845542225) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (92014331825 : Int) * (368354280794200430208419479579902615216693306786369832002699350779461546846605087305407237212890340542638521863718092441558837890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (33893873022156782920755263902858970837734112209897558109065882358333447166371302878052836641663379962027591511795673986173619329929351806640625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G024082F00AtanDown * q11EdgeS005G024082F00AtanP6) = N3.frac (33893873022156782920755263902858970837734112209897558109065882358333447166371302878052836641663379962027591511795673986173619329929351806640625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (33893873022156782920755263902858970837734112209897558109065882358333447166371302878052836641663379962027591511795673986173619329929351806640625 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2607221001704367916981174146373766987518008631530581393005067873717957474336254067542525895512567689386737808599667229705663025379180908203125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G024082F00AtanDown * q11EdgeS005G024082F00AtanP6) / (13 : Rat)) = N3.frac (2607221001704367916981174146373766987518008631530581393005067873717957474336254067542525895512567689386737808599667229705663025379180908203125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : ((164276782855084313690484202412443803438131647424942628913490025909177775616829121202395653576002257187371832328242587034822094845542225 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (2607221001704367916981174146373766987518008631530581393005067873717957474336254067542525895512567689386737808599667229705663025379180908203125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (198598444356735458907773500614470150202735395023902788604050128286121787489546156771095263375104249418477905262439483858773452168117477366498490211148391515975 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G024082F00AtanDown * q11EdgeS005G024082F00AtanH0) - ((q11EdgeS005G024082F00AtanDown * q11EdgeS005G024082F00AtanP6) / (13 : Rat))) = N3.frac (198598444356735458907773500614470150202735395023902788604050128286121787489546156771095263375104249418477905262439483858773452168117477366498490211148391515975) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt37 : ((164276782855084313690484202412443803438131647424942628913490025909177775616829121202395653576002257187371832328242587034822094845542225 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (2607221001704367916981174146373766987518008631530581393005067873717957474336254067542525895512567689386737808599667229705663025379180908203125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (198598444356739072516081862868403086110102269064947488564013429671932492513619129860154693423241863359369085681256973877376171306897849415451665755887161047225 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G024082F00AtanDown * q11EdgeS005G024082F00AtanH0) + ((q11EdgeS005G024082F00AtanDown * q11EdgeS005G024082F00AtanP6) / (13 : Rat))) = N3.frac (198598444356739072516081862868403086110102269064947488564013429671932492513619129860154693423241863359369085681256973877376171306897849415451665755887161047225) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((46007165913 : Int) * 1099511627776 - (92014331825 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G024082F00AtanUp - q11EdgeS005G024082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt47 : ((198598444356739072516081862868403086110102269064947488564013429671932492513619129860154693423241863359369085681256973877376171306897849415451665755887161047225 : Int) * 1099511627776 + (1 : Int) * ((693 * 2 ^ 520 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (198598444358902444261450845484750532990348933314831267076880254679477888286639512475156790997985235488792085617270733940643306096564394862597412537604420139193 : Int) * ((693 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G024082F00AtanDown * q11EdgeS005G024082F00AtanH0) + ((q11EdgeS005G024082F00AtanDown * q11EdgeS005G024082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G024082F00AtanUp - q11EdgeS005G024082F00AtanDown)) = N3.frac (198598444358902444261450845484750532990348933314831267076880254679477888286639512475156790997985235488792085617270733940643306096564394862597412537604420139193) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G024082F00AtanSeries.lo = N3.frac (198598444356735458907773500614470150202735395023902788604050128286121787489546156771095263375104249418477905262439483858773452168117477366498490211148391515975) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb37c59ded1e37dc
  have hBridge52 : q11EdgeS005G024082F00AtanSeries.hi = N3.frac (198598444358902444261450845484750532990348933314831267076880254679477888286639512475156790997985235488792085617270733940643306096564394862597412537604420139193) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_710a7bb9fc2516a2
  have hInt53 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt54 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt55 : (198598444356735458907773500614470150202735395023902788604050128286121787489546156771095263375104249418477905262439483858773452168117477366498490211148391515975 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (198598444356735458907773500614470150202735395023902788604050128286121787489546156771095263375104249418477905262439483858773452168117477366498490211148391515975 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G024082F00AtanDown * q11EdgeS005G024082F00AtanH0) - ((q11EdgeS005G024082F00AtanDown * q11EdgeS005G024082F00AtanP6) / (13 : Rat))) = q11EdgeS005G024082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt58 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt59 : (198598444358902444261450845484750532990348933314831267076880254679477888286639512475156790997985235488792085617270733940643306096564394862597412537604420139193 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (198598444358902444261450845484750532990348933314831267076880254679477888286639512475156790997985235488792085617270733940643306096564394862597412537604420139193 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G024082F00AtanDown * q11EdgeS005G024082F00AtanH0) + ((q11EdgeS005G024082F00AtanDown * q11EdgeS005G024082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G024082F00AtanUp - q11EdgeS005G024082F00AtanDown)) = q11EdgeS005G024082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3ea144b449d1ace8 : q11EdgeS005G024082F00AtanShifted.lo = N3.frac (824577281123837442830824666108448772097699954326627912173480311943001714390600877447881997700778263944817127292906677640796435593868456789441054504145621795899836541233510643) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8879b7baa6b74fef : q11EdgeS005G024082F00AtanShifted.hi = N3.frac (824577281124870741969874194830980872324032984511283188101316723287937968949854826275944683827453046646488082602927336174450403975914233925961814608943905582816119624578385677) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F00AtanShifted_exact : atanS q11EdgeS005G024082F00AtanReduced = q11EdgeS005G024082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G024082F00AtanReduced q11EdgeS005G024082F00AtanRatio q11EdgeS005G024082F00AtanIndex q11EdgeS005G024082F00AtanSeries q11EdgeS005G024082F00AtanShifted
    q11EdgeS005G024082F00AtanIndex_exact q11EdgeS005G024082F00AtanRatio_exact q11EdgeS005G024082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G024082F00AtanSeries.lo = N3.frac (198598444356735458907773500614470150202735395023902788604050128286121787489546156771095263375104249418477905262439483858773452168117477366498490211148391515975) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb37c59ded1e37dc
  have hBridge9 : q11EdgeS005G024082F00AtanSeries.hi = N3.frac (198598444358902444261450845484750532990348933314831267076880254679477888286639512475156790997985235488792085617270733940643306096564394862597412537604420139193) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_710a7bb9fc2516a2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((643501108793284386802 : Int) * ((693 * 2 ^ 520 : Nat) : Int) + (198598444356735458907773500614470150202735395023902788604050128286121787489546156771095263375104249418477905262439483858773452168117477366498490211148391515975 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (824577281123837442830824666108448772097699954326627912173480311943001714390600877447881997700778263944817127292906677640796435593868456789441054504145621795899836541233510643 : Int) * 1000000000000000000000 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G024082F00AtanSeries.lo) = N3.frac (824577281123837442830824666108448772097699954326627912173480311943001714390600877447881997700778263944817127292906677640796435593868456789441054504145621795899836541233510643) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((643501108793284386803 : Int) * ((693 * 2 ^ 520 : Nat) : Int) + (198598444358902444261450845484750532990348933314831267076880254679477888286639512475156790997985235488792085617270733940643306096564394862597412537604420139193 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (824577281124870741969874194830980872324032984511283188101316723287937968949854826275944683827453046646488082602927336174450403975914233925961814608943905582816119624578385677 : Int) * 1000000000000000000000 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G024082F00AtanSeries.hi) = N3.frac (824577281124870741969874194830980872324032984511283188101316723287937968949854826275944683827453046646488082602927336174450403975914233925961814608943905582816119624578385677) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G024082F00AtanShifted.lo = N3.frac (824577281123837442830824666108448772097699954326627912173480311943001714390600877447881997700778263944817127292906677640796435593868456789441054504145621795899836541233510643) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ea144b449d1ace8
  have hBridge21 : q11EdgeS005G024082F00AtanShifted.hi = N3.frac (824577281124870741969874194830980872324032984511283188101316723287937968949854826275944683827453046646488082602927336174450403975914233925961814608943905582816119624578385677) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8879b7baa6b74fef
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (824577281123837442830824666108448772097699954326627912173480311943001714390600877447881997700778263944817127292906677640796435593868456789441054504145621795899836541233510643 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (824577281123837442830824666108448772097699954326627912173480311943001714390600877447881997700778263944817127292906677640796435593868456789441054504145621795899836541233510643 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G024082F00AtanSeries.lo) = q11EdgeS005G024082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (824577281124870741969874194830980872324032984511283188101316723287937968949854826275944683827453046646488082602927336174450403975914233925961814608943905582816119624578385677 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (824577281124870741969874194830980872324032984511283188101316723287937968949854826275944683827453046646488082602927336174450403975914233925961814608943905582816119624578385677 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G024082F00AtanSeries.hi) = q11EdgeS005G024082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G024082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_62f4a25b11d21f12 : q11EdgeS005G024082F00AtanPositive.lo = N3.frac (824577281123837442830824666108448772097699954326627912173480311943001714390600877447881997700778263944817127292906677640796435593868456789441054504145621795899836541233510643) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b5f4b28d3c3ea8f0 : q11EdgeS005G024082F00AtanPositive.hi = N3.frac (824577281124870741969874194830980872324032984511283188101316723287937968949854826275944683827453046646488082602927336174450403975914233925961814608943905582816119624578385677) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F00AtanPositive_exact : atanP q11EdgeS005G024082F00AtanMagnitude = q11EdgeS005G024082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G024082F00AtanMagnitude q11EdgeS005G024082F00AtanReduced q11EdgeS005G024082F00AtanShifted q11EdgeS005G024082F00AtanPositive
    q11EdgeS005G024082F00AtanReduced_exact q11EdgeS005G024082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082F00AtanMagnitude = N3.frac (25468269252829688911869) (28631571051950000000000) := by simp only [q11EdgeS005G024082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (25468269252829688911869 : Int) * 1 ≤ (1 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G024082F00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G024082F00AtanShifted.lo = N3.frac (824577281123837442830824666108448772097699954326627912173480311943001714390600877447881997700778263944817127292906677640796435593868456789441054504145621795899836541233510643) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ea144b449d1ace8
  have hBridge10 : q11EdgeS005G024082F00AtanShifted.hi = N3.frac (824577281124870741969874194830980872324032984511283188101316723287937968949854826275944683827453046646488082602927336174450403975914233925961814608943905582816119624578385677) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8879b7baa6b74fef
  have hBridge11 : q11EdgeS005G024082F00AtanPositive.lo = N3.frac (824577281123837442830824666108448772097699954326627912173480311943001714390600877447881997700778263944817127292906677640796435593868456789441054504145621795899836541233510643) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62f4a25b11d21f12
  have hBridge12 : q11EdgeS005G024082F00AtanPositive.hi = N3.frac (824577281124870741969874194830980872324032984511283188101316723287937968949854826275944683827453046646488082602927336174450403975914233925961814608943905582816119624578385677) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5f4b28d3c3ea8f0
  have hInt13 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt14 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt15 : (824577281123837442830824666108448772097699954326627912173480311943001714390600877447881997700778263944817127292906677640796435593868456789441054504145621795899836541233510643 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (824577281123837442830824666108448772097699954326627912173480311943001714390600877447881997700778263944817127292906677640796435593868456789441054504145621795899836541233510643 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G024082F00AtanShifted.lo = q11EdgeS005G024082F00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt19 : (824577281124870741969874194830980872324032984511283188101316723287937968949854826275944683827453046646488082602927336174450403975914233925961814608943905582816119624578385677 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (824577281124870741969874194830980872324032984511283188101316723287937968949854826275944683827453046646488082602927336174450403975914233925961814608943905582816119624578385677 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G024082F00AtanShifted.hi = q11EdgeS005G024082F00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G024082F00AtanValue_exact : atanI q11EdgeS005G024082F00AtanArgument = q11EdgeS005G024082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G024082F00AtanArgument q11EdgeS005G024082F00AtanMagnitude q11EdgeS005G024082F00AtanPositive q11EdgeS005G024082F00AtanValue
    q11EdgeS005G024082F00AtanMagnitude_exact q11EdgeS005G024082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082F00AtanArgument = N3.frac (25468269252829688911869) (28631571051950000000000) := by simp only [q11EdgeS005G024082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 28631571051950000000000 ≤ (25468269252829688911869 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G024082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G024082F00AtanPositive.lo = N3.frac (824577281123837442830824666108448772097699954326627912173480311943001714390600877447881997700778263944817127292906677640796435593868456789441054504145621795899836541233510643) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62f4a25b11d21f12
  have hBridge10 : q11EdgeS005G024082F00AtanPositive.hi = N3.frac (824577281124870741969874194830980872324032984511283188101316723287937968949854826275944683827453046646488082602927336174450403975914233925961814608943905582816119624578385677) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5f4b28d3c3ea8f0
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (799337376003 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) ≤ (824577281123837442830824666108448772097699954326627912173480311943001714390600877447881997700778263944817127292906677640796435593868456789441054504145621795899836541233510643 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 600367080752948850913907523656268081368874221212139541836338312942113838985842887721881959779668833330546515683190727416146031088233089326082056053553366103983030003950419968 rfl
  have hInt13 : (824577281123837442830824666108448772097699954326627912173480311943001714390600877447881997700778263944817127292906677640796435593868456789441054504145621795899836541233510643 : Int) * 1099511627776 < ((799337376003 : Int)+1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 533862764883064307045662706294495024874192247741782407719622146103196521468376845545171127211256957122235720367008837188547748304916199366896278756165417896016969996049580031 rfl
  have hBridge14 : (rdn q11EdgeS005G024082F00AtanPositive.lo) = N3.frac (799337376003) 1099511627776 := root129_rdn_cert (799337376003 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((799337376005 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (824577281124870741969874194830980872324032984511283188101316723287937968949854826275944683827453046646488082602927336174450403975914233925961814608943905582816119624578385677 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 602261653472822384151272661972913012930672045100058939993552519298814198630634726161991735274062110939529268158331215676641724017948920676665075927346526512118853424593764351 rfl
  have hInt17 : (824577281124870741969874194830980872324032984511283188101316723287937968949854826275944683827453046646488082602927336174450403975914233925961814608943905582816119624578385677 : Int) * 1099511627776 ≤ (799337376005 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 531968192163190773808297567977850093312394423853863009562407939746496161823585007105061351716863679513252967891868348928052055375200368016313258882372257487881146575406235648 rfl
  have hBridge18 : (rup q11EdgeS005G024082F00AtanPositive.hi) = N3.frac (799337376005) 1099511627776 := root129_rup_cert (799337376005 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G024082F00AtanValue.lo = N3.frac (799337376003) (1099511627776) := by simp only [q11EdgeS005G024082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G024082F00AtanValue.hi = N3.frac (799337376005) (1099511627776) := by simp only [q11EdgeS005G024082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (799337376003 : Int) * 1099511627776 = (799337376003 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G024082F00AtanPositive.lo) = q11EdgeS005G024082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (799337376005 : Int) * 1099511627776 = (799337376005 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G024082F00AtanPositive.hi) = q11EdgeS005G024082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G024082F00 : EV := ⟨⟨((-98515852439 : Rat) / 1099511627776), ((-98515852435 : Rat) / 1099511627776)⟩, ⟨((15153759025 : Rat) / 274877906944), ((60615036101 : Rat) / 1099511627776)⟩, ⟨((799337376003 : Rat) / 1099511627776), ((799337376005 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G024082F00AtU_exact : edge q11EdgeS005G024082F00U q11EdgeS005G024082Y = q11EdgeS005G024082F00 := by
  refine q11Edge082_exact q11EdgeS005G024082F00U q11EdgeS005G024082Y q11EdgeS005G024082F00LogArgument q11EdgeS005G024082F00AtanArgument q11EdgeS005G024082F00LogValue q11EdgeS005G024082F00AtanValue q11EdgeS005G024082F00
    q11EdgeS005G024082F00LogArgument_exact q11EdgeS005G024082F00AtanArgument_exact q11EdgeS005G024082F00LogValue_exact q11EdgeS005G024082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082F00U = N3.frac (25468269252829688911869) (36264348921754399405000) := by simp only [q11EdgeS005G024082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G024082Y = N3.frac (5726314210390000000) (7252869784350879881) := by simp only [q11EdgeS005G024082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (36264348921754399405000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 36264348921754399405000 ≤ (25468269252829688911869 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G024082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (7252869784350879881 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 7252869784350879881 ≤ (5726314210390000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G024082F00LogValue.lo = N3.frac (15153759025) (137438953472) := by simp only [q11EdgeS005G024082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G024082F00LogValue.hi = N3.frac (60615036101) (549755813888) := by simp only [q11EdgeS005G024082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (15153759025 : Int) * (274877906944 : Int) = (15153759025 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F00LogValue.lo) = N3.frac (15153759025) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (60615036101 : Int) * (1099511627776 : Int) = (60615036101 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F00LogValue.hi) = N3.frac (60615036101) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G024082F00AtanValue.lo = N3.frac (799337376003) (1099511627776) := by simp only [q11EdgeS005G024082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G024082F00AtanValue.hi = N3.frac (799337376005) (1099511627776) := by simp only [q11EdgeS005G024082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((15153759025 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-259724147919 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F00LogValue.lo) - (1 : Rat)) = N3.frac (-259724147919) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (9968268328298752536870198968320000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (25468269252829688911869 : Int) * (-259724147919 : Int) * (9968268328298752536870198968320000 : Int) = (-6614724530662857732261018310750611 : Int) * 36264348921754399405000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F00LogValue.lo) - (1 : Rat))) = N3.frac (-6614724530662857732261018310750611) (9968268328298752536870198968320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (5726314210390000000 : Int) * (799337376003 : Int) * (62301677051867203355438743552 : Int) = (35759820117983074056806015625 : Int) * 7252869784350879881 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G024082Y * q11EdgeS005G024082F00AtanValue.lo) = N3.frac (35759820117983074056806015625) (62301677051867203355438743552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (9968268328298752536870198968320000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (9968268328298752536870198968320000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-6614724530662857732261018310750611 : Int) * 62301677051867203355438743552 + (35759820117983074056806015625 : Int) * 9968268328298752536870198968320000) * (9968268328298752536870198968320000 : Int) = (-893153311785565883172055810750611 : Int) * 9968268328298752536870198968320000 * 62301677051867203355438743552 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082F00AtanValue.lo)) = N3.frac (-893153311785565883172055810750611) (9968268328298752536870198968320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((60615036101 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1038896591675 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F00LogValue.hi) - (1 : Rat)) = N3.frac (-1038896591675) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (25468269252829688911869 : Int) * (-1038896591675 : Int) * (1594922932527800405899231834931200 : Int) = (-1058355924905038506391649742163623 : Int) * 36264348921754399405000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F00LogValue.hi) - (1 : Rat))) = N3.frac (-1058355924905038506391649742163623) (1594922932527800405899231834931200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (5726314210390000000 : Int) * (799337376005 : Int) * (62301677051867203355438743552 : Int) = (35759820118072547716343359375 : Int) * 7252869784350879881 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G024082Y * q11EdgeS005G024082F00AtanValue.hi) = N3.frac (35759820118072547716343359375) (62301677051867203355438743552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-1058355924905038506391649742163623 : Int) * 62301677051867203355438743552 + (35759820118072547716343359375 : Int) * 1594922932527800405899231834931200) * (1594922932527800405899231834931200 : Int) = (-142904529882381284853259742163623 : Int) * 1594922932527800405899231834931200 * 62301677051867203355438743552 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082F00AtanValue.hi)) = N3.frac (-142904529882381284853259742163623) (1594922932527800405899231834931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (9968268328298752536870198968320000 : Nat) := by decide +kernel
  have hInt79 : (-98515852439 : Int) * 9968268328298752536870198968320000 ≤ (-893153311785565883172055810750611 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-893153311785565883172055810750611 : Int) * 1099511627776 < ((-98515852439 : Int)+1) * 9968268328298752536870198968320000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082F00AtanValue.lo))) = N3.frac (-98515852439) 1099511627776 := root129_rdn_cert (-98515852439 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1594922932527800405899231834931200 : Nat) := by decide +kernel
  have hInt83 : ((-98515852435 : Int)-1) * 1594922932527800405899231834931200 < (-142904529882381284853259742163623 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-142904529882381284853259742163623 : Int) * 1099511627776 ≤ (-98515852435 : Int) * 1594922932527800405899231834931200 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082F00AtanValue.hi))) = N3.frac (-98515852435) 1099511627776 := root129_rup_cert (-98515852435 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G024082F00.g.lo = N3.frac (-98515852439) (1099511627776) := by simp only [q11EdgeS005G024082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-98515852439 : Int) * 1099511627776 = (-98515852439 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082F00AtanValue.lo))) = q11EdgeS005G024082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G024082F00.g.hi = N3.frac (-98515852435) (1099511627776) := by simp only [q11EdgeS005G024082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-98515852435 : Int) * 1099511627776 = (-98515852435 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082F00AtanValue.hi))) = q11EdgeS005G024082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G024082F00.l.lo = N3.frac (15153759025) (274877906944) := by simp only [q11EdgeS005G024082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (15153759025 : Int) * 274877906944 = (15153759025 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F00LogValue.lo) = q11EdgeS005G024082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G024082F00.l.hi = N3.frac (60615036101) (1099511627776) := by simp only [q11EdgeS005G024082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (60615036101 : Int) * 1099511627776 = (60615036101 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F00LogValue.hi) = q11EdgeS005G024082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G024082F00.a.lo = N3.frac (799337376003) (1099511627776) := by simp only [q11EdgeS005G024082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (799337376003 : Int) * 1099511627776 = (799337376003 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G024082F00AtanValue.lo = q11EdgeS005G024082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G024082F00.a.hi = N3.frac (799337376005) (1099511627776) := by simp only [q11EdgeS005G024082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (799337376005 : Int) * 1099511627776 = (799337376005 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G024082F00AtanValue.hi = q11EdgeS005G024082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G024082F00_exact : edge (q11EdgeS005G024082X + frequencyEdge 0) q11EdgeS005G024082Y = q11EdgeS005G024082F00 := by
  rw [q11EdgeS005G024082F00U_exact]
  exact q11EdgeS005G024082F00AtU_exact

end Li2Lean.P0.Q11Data
end
